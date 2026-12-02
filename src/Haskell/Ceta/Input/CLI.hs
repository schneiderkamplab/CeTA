-- Shared command-line and companion-field handling; no checking logic.
module Ceta.Input.CLI (Command(..), Options(..), Parameter(..), parse, categories,
                       categoryMatches, compose, usage) where
import qualified Ceta.Input.Cpf4 as XML
import Data.Char (isSpace)
import Data.List (nub)
import Control.Monad (unless)

categories = ["cpf","cycle","conditional","conditional-erasure","lp","prolog",
              "higher-order","higher-order-delegation","its"]
data Parameter = Literal String | File String deriving (Eq,Show)
data Options = Options {category :: String, input :: Maybe Parameter,
                        property :: Maybe Parameter, answer :: Maybe Parameter} deriving (Eq,Show)
data Command = Check Options FilePath | Help | Version | Categories | Unsupported String deriving (Eq,Show)
parse = go (Options "cpf" Nothing Nothing Nothing)
 where
 go o ["--help"] = Right Help
 go o ["--version"] = Right Version
 go o ["--list-categories"] = Right Categories
 go o ("--category":v:rest)
   | v `elem` categories = go (o {category=v}) rest
   | otherwise = Left ("unknown category: "++v)
 go o ("--inputf":v:rest) = go (o {input=Just (File v)}) rest
 go o ("--propertyf":v:rest) = go (o {property=Just (File v)}) rest
 go o ("--property":v:rest) = go (o {property=Just (Literal v)}) rest
 go o ("--answerf":v:rest) = go (o {answer=Just (File v)}) rest
 go o ("--answer":v:rest) = go (o {answer=Just (Literal v)}) rest
 go _ ("--allow-assumptions":_) = Right (Unsupported "axiomatic assumptions are not supported")
 go o [path] | take 2 path /= "--" = Right (Check o path)
 go _ _ = Left "expected options followed by one certificate file"

categoryMatches "cpf" _ = True
categoryMatches "cycle" t = t == "cycleInput"
categoryMatches c t | c `elem` ["conditional","conditional-erasure"] = t `elem` ["ctrsInput","conditionalInput"]
categoryMatches "lp" t = t `elem` ["logicProgramInput","logicProgramTriplesInput","logicProgramWithCutInput"]
categoryMatches "prolog" t = t == "prologInput"
categoryMatches c t | c `elem` ["higher-order","higher-order-delegation"] = t == "higherOrderInput"
categoryMatches "its" t = t == "lts"
categoryMatches _ _ = False

label (XML.Element tag _ _) = tag
label _ = ""
element tag children = XML.Element tag [] children
companion tag source = do
 n <- XML.parseXML source
 unless (label n == tag) (Left ("expected external "++tag++" element"))
 cs <- XML.elems n
 unless (length cs == 1) (Left "expected one external field child")
 pure n
propertyNode source = case filter (not . isSpace) source of
 "SN" -> marker "termination"
 "CR" -> marker "confluence"
 "COM" -> marker "commutation"
 "INF" -> marker "infeasibility"
 "DC" -> complex "derivationalComplexity"
 "RC" -> complex "runtimeComplexity"
 _ -> companion "property" source
 where
 marker tag = Right (element "property" [element tag []])
 complex tag = Right (element "property" [element "complexity" [element tag []]])
answerNode source = case filter (not . isSpace) source of
 "YES" -> Right (element "answer" [element "yes" []])
 "NO" -> Right (element "answer" [element "no" []])
 _ -> companion "answer" source

compose source Nothing Nothing Nothing = Right source
compose source inp prop ans = do
 root <- XML.parseXML source
 unless (label root == "certificationProblem") (Left "expected certificationProblem")
 cs <- XML.elems root
 let names = map label cs
     order = ["cpfVersion","lookupTables","input","property","answer","proof","metaInformation"]
 unless (names == filter (`elem` names) order && all (`elem` names) ["cpfVersion","lookupTables","proof"])
   (Left "invalid CPF fields for external parameters")
 i <- mapM (companion "input") inp
 p <- mapM propertyNode prop
 a <- mapM answerNode ans
 let replacements = [("input",i),("property",p),("answer",a)]
     choose tag = case lookup tag replacements of
       Just (Just n) -> [n]
       _ -> filter ((==tag) . label) cs
 pure (XML.renderXML (element "certificationProblem" (concatMap choose order)))

usage = "usage: ceta [OPTIONS] CERTIFICATE\n" ++
 "  --category CATEGORY   Select a category (default: cpf)\n" ++
 "  --inputf FILE         Read the input from a file\n" ++
 "  --propertyf FILE     Read the property from a file\n" ++
 "  --property VALUE     Set the property (e.g. SN or XML)\n" ++
 "  --answerf FILE       Read the answer from a file\n" ++
 "  --answer VALUE       Set the answer (YES, NO or XML)\n" ++
 "  --list-categories | --version | --help\n" ++
 "Explicit input, property and answer replace the corresponding CPF fields.\n" ++
 "Verdicts: CERTIFIED (0), REJECTED (1), UNSUPPORTED (2), ERROR (4)."
