import Ceta.Input.Version
import Control.Monad (unless)
main = mapM_ check [
 ("<proof><relativeAdpTerminationProof/></proof>", Just "relativeAdpTerminationProof"),
 ("<p><sparseTiling x='1'/></p>", Just "sparseTiling"),
 ("<!-- <sparseTiling/> --><p/>", Nothing),
 ("<![CDATA[<sparseTiling/>]]><p/>", Nothing),
 ("<?test <sparseTiling/>?><p/>", Nothing),
 ("<p attr='<sparseTiling/>'/>", Nothing),
 ("<p attr=\"<sparseTiling/>\"/>", Nothing),
 ("<sparseTilingOther/>", Nothing),
 ("<p attr='>'><sparseRuleRemoval/></p>", Just "sparseRuleRemoval")]
 where check (input,expected) = unless (cpf3Extension input == expected) (error input)
