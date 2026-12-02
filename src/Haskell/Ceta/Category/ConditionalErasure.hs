-- Parsing and invocation only; the original CTRS and its erasure proof are
-- checked together by the Isabelle-generated function.
module Ceta.Category.ConditionalErasure (run) where
import Ceta.Input.Result
import Ceta.Input.Characters (cachedCharacters)
import qualified Conditional_Erasure_Generated as C
run :: [String] -> IO ()
run [path] = do
  source <- readFile path
  if C.check_conditional_erasure_xml (cachedCharacters C.explode source)
    then certified else rejected "conditional erasure proof obligations failed"
run _ = usageError "expected one CPF certificate file"
