-- Version eligibility only; mathematical acceptance remains in generated code.
module Ceta.Input.Version (cpf3Extension) where
import Data.Char (isAlphaNum)
import Data.List (isPrefixOf)

-- Scan XML markup without confusing text, comments or quoted attributes with
-- element names. The generated parser still validates the complete XML.
cpf3Extension :: String -> Maybe String
cpf3Extension = scan
  where
    extensions = ["relativeAdpTerminationProof", "relativeAdpComposition",
      "rfcMatchboxRelativeBounds", "rfcMatchboxAbsoluteBounds", "sparseTiling", "sparseRuleRemoval"]
    scan [] = Nothing
    scan s
      | "<!--" `isPrefixOf` s = scan (after "-->" (drop 4 s))
      | "<![CDATA[" `isPrefixOf` s = scan (after "]]>" (drop 9 s))
      | "<?" `isPrefixOf` s = scan (after "?>" (drop 2 s))
    scan ('<':s) =
      let (name,rest) = span (\c -> isAlphaNum c || c `elem` "_:-.") s
      in if name `elem` extensions then Just name else scan (endTag rest)
    scan (_:s) = scan s
    after _ [] = []
    after delimiter s
      | delimiter `isPrefixOf` s = drop (length delimiter) s
      | otherwise = after delimiter (tail s)
    endTag [] = []
    endTag ('>':s) = s
    endTag ('"':s) = endTag (after "\"" s)
    endTag ('\'':s) = endTag (after "'" s)
    endTag (_:s) = endTag s
