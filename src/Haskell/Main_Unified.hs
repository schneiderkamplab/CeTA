-- Shared CLI and routing only. Acceptance remains in generated checkers.
module Main (main) where
import System.Environment (getArgs)
import System.IO (openTempFile, hPutStr, hClose, withFile, IOMode(ReadMode), hGetContents)
import System.Directory (getTemporaryDirectory, removeFile)
import Control.Exception (IOException, catch, bracket, evaluate)
import Data.List (isPrefixOf)
import qualified Ceta.Input.CLI as CLI
import qualified Ceta.Input.Cpf4 as XML
import Ceta.Input.Result
import Ceta.Input.Version (cpf3Extension)
import qualified Ceta.Category.Rewriting as Rewriting
import qualified Ceta.Category.Cycle as Cycle
import qualified Ceta.Category.Conditional as Conditional
import qualified Ceta.Category.ConditionalErasure as ConditionalErasure
import qualified Ceta.Category.LogicProgramming as LogicProgramming
import qualified Ceta.Category.HigherOrder as HigherOrder
import qualified Ceta.Category.HigherOrderDelegation as HigherOrderDelegation
import qualified Ceta.Category.ITS as ITS

main = (getArgs >>= dispatch) `catch` ioErrorResult
 where ioErrorResult e = usageError (show (e :: IOException))

readParameter Nothing = pure Nothing
readParameter (Just (CLI.Literal s)) = pure (Just s)
readParameter (Just (CLI.File path)) = Just <$> readFile path

dispatch args = case CLI.parse args of
 Left message -> usageError message
 Right CLI.Help -> putStrLn CLI.usage
 Right CLI.Version -> putStrLn "CeTA 3.9"
 Right CLI.Categories -> mapM_ putStrLn CLI.categories
 Right (CLI.Check options path) -> do
   source <- readFile path
   i <- readParameter (CLI.input options)
   p <- readParameter (CLI.property options)
   a <- readParameter (CLI.answer options)
   document <- either unsupported pure (CLI.compose source i p a)
   version <- either unsupported pure (XML.versionTag document)
   if version `elem` ["3.0","4.0","5.0","6.0"] then pure ()
     else unsupported "unsupported CPF version"
   input <- either unsupported pure (XML.inputTag document)
   if not (CLI.categoryMatches (CLI.category options) input)
     then unsupported "certificate input does not match the selected category"
     else if i == Nothing && p == Nothing && a == Nothing
       then route input document path
       else do
         tmp <- getTemporaryDirectory
         bracket (openTempFile tmp "ceta-companion.xml")
           (\(name, handle) -> do hClose handle; removeFile name)
           (\(name, handle) -> do hPutStr handle document; hClose handle; route input document name)

route input source path = do
 version <- either unsupported pure (XML.versionTag source)
 -- Scan a separate lazy stream so retaining the parser's input does not force
 -- multi-gigabyte certificates into memory before generated checking starts.
 extension <- if version == "3.0"
   then withFile path ReadMode (\handle -> hGetContents handle >>= evaluate . cpf3Extension)
   else pure Nothing
 case extension of
   Just constructor -> rejected (constructor ++ " requires CPF 4 or later")
   Nothing -> routeChecked input source path

routeChecked input source path = case input of
 "lts" -> either unsupported (const (ITS.run [path])) (XML.proofTag source)
 "cycleInput" -> Cycle.run [path]
 "conditionalInput" -> Conditional.run [path]
 "ctrsInput" -> do
   proof <- either unsupported pure (XML.proofTag source)
   if proof == "conditionalErasureProof" then ConditionalErasure.run [path]
   else Rewriting.run [path]
 "higherOrderInput" -> do
   proof <- either unsupported pure (XML.proofTag source)
   if XML.higherAnswerMismatch source then rejected "higher-order answer/proof mismatch"
   else if "ho-ceta-" `isPrefixOf` proof then HigherOrderDelegation.run [path]
   else HigherOrder.run [path]
 "logicProgramInput" -> LogicProgramming.run [path]
 "logicProgramTriplesInput" -> LogicProgramming.run [path]
 "logicProgramWithCutInput" -> LogicProgramming.run [path]
 "prologInput" -> LogicProgramming.runProlog [path]
 _ -> Rewriting.run [path]
