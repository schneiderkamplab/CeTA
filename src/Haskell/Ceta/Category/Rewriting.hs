-- One CPF route; all CLI and companion-field parsing belongs to the dispatcher.
module Ceta.Category.Rewriting (run) where
import Ceta.Input.Result
import Ceta.Input.Characters (cachedCharacters)
import Ceta_Relative (Cert_result(..), certify_proof_composed, explode)

run :: [String] -> IO ()
run [path] = do
  proof <- readFile path
  case certify_proof_composed False Nothing Nothing Nothing (cachedCharacters explode proof) of
    Certified -> certified
    Error message -> rejected message
    Unsupported message -> unsupported message
run _ = usageError "expected one CPF certificate file"
