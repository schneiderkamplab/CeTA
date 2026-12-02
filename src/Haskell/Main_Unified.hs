-- Shared CLI and routing only. Acceptance remains in generated checkers.
module Main (main) where
import System.Environment (getArgs)
import System.IO (openTempFile, hPutStr, hClose)
import System.Directory (getTemporaryDirectory, removeFile)
import Control.Exception (IOException, catch, bracket)
import Data.List (isPrefixOf)
import qualified Ceta.Input.CLI as CLI
import qualified Ceta.Input.Cpf4 as XML
import Ceta.Input.Result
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
 Right (CLI.Unsupported message) -> unsupported message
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

route input source path = case input of
 "lts" -> ITS.run [path]
 "cycleInput" -> Cycle.run [path]
 "conditionalInput" -> do
   (_,_,property,_,_) <- either unsupported pure (XML.envelope source)
   Conditional.run (if property == "termination" then ["--ordinary",path] else [path])
 "ctrsInput" -> do
   proof <- either unsupported pure (XML.proofTag source)
   if proof == "conditionalErasureProof" then ConditionalErasure.run [path]
   else Rewriting.run [path]
 "higherOrderInput" -> do
   proof <- either unsupported pure (XML.proofTag source)
   if "ho-ceta-" `isPrefixOf` proof then HigherOrderDelegation.run [path]
   else HigherOrder.run [path]
 "logicProgramInput" -> LogicProgramming.run [path]
 "logicProgramTriplesInput" -> LogicProgramming.run [path]
 "logicProgramWithCutInput" -> LogicProgramming.run [path]
 "prologInput" -> LogicProgramming.runProlog [path]
 _ -> Rewriting.run [path]
