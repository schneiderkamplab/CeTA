{-# LANGUAGE CPP #-}
-- Every acceptance branch is generated from Isabelle.
module Ceta.Category.LogicProgramming (run, runProlog) where
import Ceta.Input.Result
import Ceta.Input.Characters (cachedCharacters)
import qualified Ceta.Input.Cpf6 as CPF6
import qualified Ceta.Input.Cpf4 as X
#ifdef LP_SEG_TRIPLES
import qualified LP_Triples_Generated as T
#endif
#ifdef LP_SEG_PROJECTED
import qualified LP_SEG_Projected_Generated as G
#endif
import qualified LP_Finite_Generated as F
import qualified LP_Cut_Projected_Generated as P
import qualified LP_Return_Module_Generated as R
import qualified LP_SEG_Certificate_Generated as S
import qualified LP_Cut_NO_Generated as N
#ifdef LP_PROLOG_STATIC
import qualified Prolog_Static_Generated as PS
#endif
#ifdef LP_PROLOG_CONTEXT
import qualified Prolog_Context_Generated as PC
#endif
#ifdef LP_PROLOG_CONTEXT_ITS
import qualified Prolog_Context_ITS_Generated as PCI
#endif
#ifdef LP_PROLOG_RATIONAL_NO
import qualified Prolog_Rational_NO_Generated as PR
#endif
#ifdef LP_PROLOG_STABLE_MIXED
import qualified Prolog_Stable_Mixed_Generated as PSM
#endif
#ifdef LP_PROLOG_STABLE_GUARDED
import qualified Prolog_Stable_Guarded_Generated as PSG
#endif
#ifdef LP_PROLOG_GUARDED
import qualified Prolog_Guarded_Generated as PG
#endif
#ifdef LP_PROLOG_RECURRENCE
import qualified Prolog_Recurrence_Generated as PREC
#endif
#ifdef LP_PROLOG_HELPER_INTEGER_CALLS
import qualified Prolog_Helper_Integer_Calls_Generated as PHIC
#endif
#ifdef LP_PROLOG_PARTIAL_INTEGER_CALLS
import qualified Prolog_Partial_Integer_Calls_Generated as PPIC
#endif
#ifdef LP_PROLOG_INTEGER_CALLS
import qualified Prolog_Integer_Calls_Generated as PIC
#endif

decodeFailure :: CPF6.DecodeError -> IO a
decodeFailure (CPF6.Unsupported message) = unsupported message
decodeFailure (CPF6.Rejected message) = rejected message

-- Select exactly one generated criterion from the validated CPF constructor.
run :: [String] -> IO ()
run [path] = do
  source <- readFile path
  input <- either decodeFailure return (CPF6.logicProgramming source)
  root <- either unsupported return (X.parseXML input)
  let tag (X.Element name _ _) = name
      tag _ = ""
      xml = decodeR input
      decide ok = if ok then certified else rejected "LP proof obligations failed"
  case tag root of
    "lpSymbolicGraphTerminationProof" -> decide (R.check_lp_seg_xml xml)
    "lpFiniteTerminationProof" -> decide (F.check_lp_finite_xml (decodeF input))
    "lpTocl09TerminationProof" -> decide (R.check_lp_tocl09_xml xml)
    "lpTocl09SourceLoopProof" -> decide (R.check_lp_nontermination_xml xml)
    "lpTocl09SourceTraceProof" -> decide (R.check_lp_source_trace_xml xml)
    "lpTocl09SourceUnifyProof" -> decide (R.check_lp_source_unify_xml xml)
    "lpTocl09SourceNeutralProof" -> decide (R.check_lp_source_neutral_xml xml)
    "lpTocl09RecurrentPairProof" -> decide (R.check_lp_recurrent_pair_xml xml)
    "lpTocl09AffineLoopProof" -> decide (R.check_lp_affine_loop_xml xml)
    "lpTocl09PatternLoopProof" -> decide (R.check_lp_pattern_loop_xml xml)
    "lpTocl09PiDpTerminationProof" -> decide (R.check_lp_pidp_xml xml)
    "lpTocl09ModeTerminationProof" -> decide (R.check_lp_mode_tocl09_xml xml)
    "lpTocl09PiDpModeTerminationProof" -> decide (R.check_lp_pidp_mode_xml xml)
    "lpTocl09SimplificationProof" -> decide (R.check_lp_simplify_xml xml)
    "lpTocl09SourceGraphProof" -> decide (R.check_lp_source_graph_xml xml)
    "lpConstructorQDpTerminationProof" -> decide (R.check_lp_constructor_xml xml)
    "lpCutProjectedGraphTerminationProof" -> decide (P.check_lpc_projected_xml (decodeP input))
    "lpCutSourceNonterminationProof" -> decide (N.check_lpc_no_xml (decodeN input))
    "lpCutSEGFreeTerminationProof" -> decide (S.check_lpc_seg_free_certificate_xml (decodeS input))
    "lpCutSEGTerminationProof" -> decide (S.check_lpc_seg_certificate_xml (decodeS input))
    "lpCutGraphTerminationProof" -> decide (R.check_lpc_xml xml)
    "lpCutConstructorGraphTerminationProof" -> decide (R.check_lpc_constructor_xml xml)
    "lpCutMguConstructorGraphTerminationProof" -> decide (R.check_lpc_mgu_constructor_xml xml)
    "lpCutReturnConstructorGraphTerminationProof" -> decide (R.check_lpc_return_constructor_xml xml)
    "lpCutReturnModuleConstructorGraphTerminationProof" -> decide (R.check_lpc_return_module_constructor_xml xml)
    "lpCutReturnComposedConstructorGraphTerminationProof" -> decide (R.check_lpc_return_composed_constructor_xml xml)
    "lpCutReturnNestedConstructorGraphTerminationProof" -> decide (R.check_lpc_return_nested_constructor_xml xml)
    "lpAnswerGraphTerminationProof" -> do
      fields <- either unsupported return (X.elems root)
      case reverse fields of
        child : _ -> case tag child of
          "lpTocl09TerminationProof" -> decide (R.check_lp_residual_xml xml)
          "lpConstructorQDpTerminationProof" -> decide (R.check_lp_residual_constructor_xml xml)
          _ -> unsupported "unsupported LP answer-graph child constructor"
        [] -> unsupported "missing LP answer-graph child"
#ifdef LP_SEG_TRIPLES
    "lpInitialDependencyTriplesProof" -> decide (T.check_lp_initial_triples_xml (decodeT input))
    "lpDependencyTriplesPiDpProof" -> decide (T.check_lp_triple_pidp_xml (decodeT input))
    "lpCutSEGDependencyTriplesProof" -> decide (T.check_lpc_seg_triples_xml (decodeT input))
    "lpCutReturnDependencyTriplesProof" -> decide (T.check_lpc_return_triples_xml (decodeT input))
    "lpCutReturnModuleDependencyTriplesProof" -> decide (T.check_lpc_return_module_triples_xml (decodeT input))
    "lpCutReturnComposedDependencyTriplesProof" -> decide (T.check_lpc_return_composed_triples_xml (decodeT input))
    "lpCutReturnNestedDependencyTriplesProof" -> decide (T.check_lpc_return_nested_triples_xml (decodeT input))
#endif
#ifdef LP_SEG_PROJECTED
    "lpCutSEGProjectedTerminationProof" -> decide (G.check_lpc_seg_projected_certificate_xml (decodeG input))
#endif
#ifdef LP_PROLOG_STATIC
    "lpCutUniformRecursionProof" -> decide (PS.check_lpc_uniform_xml (cachedCharacters PS.explode input))
#endif
    _ -> unsupported "LP constructor unavailable in this build"
run _ = usageError "expected one CPF certificate file"

-- Prolog uses one generated criterion selected by its CPF constructor.
runProlog :: [String] -> IO ()
runProlog [path] = do
  source <- readFile path
  input <- either decodeFailure return (CPF6.prologCertificate source)
  root <- either unsupported return (X.parseXML input)
  let tag (X.Element name _ _) = name
      tag _ = ""
      decide ok = if ok then certified else rejected "Prolog proof obligations failed"
  case tag root of
#ifdef LP_PROLOG_STATIC
    "prologStaticSEGProof" -> decide (PS.check_lpp_static_xml (cachedCharacters PS.explode input))
    "prologUndefinedQueryProof" -> decide (PS.check_lpp_undefined_xml (cachedCharacters PS.explode input))
    "prologVarReturnDependencyTriplesProof" -> decide (PS.check_lpp_return_triples_xml (cachedCharacters PS.explode input))
    "prologModularReturnDependencyTriplesProof" -> decide (PS.check_lpp_module_triples_xml (cachedCharacters PS.explode input))
    "prologTestSourceNonterminationProof" -> decide (PS.check_lpp_test_no_xml (cachedCharacters PS.explode input))
    "prologIntegerSourceNonterminationProof" -> decide (PS.check_lpp_integer_no_xml (cachedCharacters PS.explode input))
    "prologStaticNonterminationProof" -> decide (PS.check_lpp_static_no_xml (cachedCharacters PS.explode input))
    "prologStaticUniformRecursionProof" -> decide (PS.check_lpp_uniform_xml (cachedCharacters PS.explode input))
#endif
#ifdef LP_PROLOG_CONTEXT
    "prologEstablishedFiniteSEGConstructorTriplesProof" -> decide (PC.check_lpp_established_finite_constructor_triples_xml (cachedCharacters PC.explode input))
    "prologEstablishedSEGConstructorTriplesProof" -> decide (PC.check_lpp_established_constructor_triples_xml (cachedCharacters PC.explode input))
    "prologEstablishedFiniteSEGDependencyTriplesProof" -> decide (PC.check_lpp_established_finite_triples_xml (cachedCharacters PC.explode input))
    "prologEstablishedSEGDependencyTriplesProof" -> decide (PC.check_lpp_established_triples_xml (cachedCharacters PC.explode input))
    "prologContextComposedDependencyTriplesProof" -> decide (PC.check_lpp_context_composed_certificate_xml (cachedCharacters PC.explode input))
    "prologContextDependencyTriplesProof" -> decide (PC.check_lpp_context_certificate_xml (cachedCharacters PC.explode input))
#endif
#ifdef LP_PROLOG_CONTEXT_ITS
    "prologContextITSProof" -> decide (PCI.check_lpp_context_its_xml (cachedCharacters PCI.explode input))
#endif
#ifdef LP_PROLOG_STABLE_MIXED
    "prologEstablishedFiniteLocalSEGMixedProof" -> decide (PSM.check_lpp_established_finite_local_mixed_xml (cachedCharacters PSM.explode input))
    "prologEstablishedFiniteDirectProof" -> decide (PSM.check_lpp_established_finite_direct_xml (cachedCharacters PSM.explode input))
    "prologEstablishedStoppedSEGMixedProof" -> decide (PSM.check_lpp_established_stopped_mixed_xml (cachedCharacters PSM.explode input))
    "prologEstablishedStableSEGMixedProof" -> decide (PSM.check_lpp_established_stable_mixed_xml (cachedCharacters PSM.explode input))
    "prologCallTraceNonterminationProof" -> decide (PSM.check_lpp_call_trace_xml (cachedCharacters PSM.explode input))
    "prologGuardedDomainGraphNonterminationProof" -> decide (PSM.check_lpp_guarded_domain_graph_xml (cachedCharacters PSM.explode input))
    "prologDomainGraphNonterminationProof" -> decide (PSM.check_lpp_domain_graph_xml (cachedCharacters PSM.explode input))
    "prologScalarDomainRecurrenceNonterminationProof" -> decide (PSM.check_lpp_domain_recurrence_xml (cachedCharacters PSM.explode input))
    "prologScalarRecurrenceNonterminationProof" -> decide (PSM.check_lpp_scalar_recurrence_xml (cachedCharacters PSM.explode input))
    "prologBinary64SourceNonterminationProof" -> decide (PSM.check_lpp_machine_no_xml (cachedCharacters PSM.explode input))
    "prologGroundIntegerSourceNonterminationProof" -> decide (PSM.check_lpp_ground_integer_no_xml (cachedCharacters PSM.explode input))
#endif
#ifdef LP_PROLOG_STABLE_GUARDED
    "prologEstablishedStableSEGGuardedProof" -> decide (PSG.check_lpp_established_stable_guarded_xml (cachedCharacters PSG.explode input))
#endif
#ifdef LP_PROLOG_GUARDED
    "prologEstablishedFiniteSEGGuardedProof" -> decide (PG.check_lpp_established_finite_guarded_xml (cachedCharacters PG.explode input))
#endif
#ifdef LP_PROLOG_HELPER_INTEGER_CALLS
    "prologHelperIntegerCallsProof" -> decide (PHIC.check_lpp_helper_integer_calls_xml (cachedCharacters PHIC.explode input))
#endif
#ifdef LP_PROLOG_PARTIAL_INTEGER_CALLS
    "prologPartialIntegerCallsProof" -> decide (PPIC.check_lpp_partial_integer_calls_xml (cachedCharacters PPIC.explode input))
#endif
#ifdef LP_PROLOG_INTEGER_CALLS
    "prologIntegerCallsProof" -> decide (PIC.check_lpp_integer_calls_xml (cachedCharacters PIC.explode input))
#endif
#ifdef LP_PROLOG_RECURRENCE
    "prologIntegerRecurrenceProof" -> decide (PREC.check_lpp_integer_recurrence_xml (cachedCharacters PREC.explode input))
#endif
#ifdef LP_PROLOG_RATIONAL_NO
    "prologRationalSourceNonterminationProof" -> decide (PR.check_lpp_rational_no_xml (cachedCharacters PR.explode input))
#endif
    _ -> unsupported "Prolog constructor unavailable in this build"
runProlog _ = usageError "expected one CPF certificate file"

#ifdef LP_SEG_TRIPLES
decodeT = cachedCharacters T.explode
#endif

#ifdef LP_SEG_PROJECTED
decodeG = cachedCharacters G.explode
#endif

decodeP = cachedCharacters P.explode

decodeR = cachedCharacters R.explode

decodeS = cachedCharacters S.explode

decodeN = cachedCharacters N.explode

decodeF = cachedCharacters F.explode
