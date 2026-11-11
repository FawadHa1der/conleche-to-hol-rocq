(* A constructed state invariant for the actual checker after Nat basis
   installation. It is deliberately restricted to primitive recursors. *)
open Con_leche;;
open Source_basis_model;;
open Source_basis_native;;
open Source_basis_reduce;;
open Source_structure_invariant;;
open Source_basis_recursors;;
open Source_builtin_semantics;;
let SOURCE_NAT_INTERPRETATION_SUPPORTED = prove
 (`!S env cval. NatInterpretation S env cval ==> source_natLitSupported env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NAT_SUPPORTED;SOURCE_OPT_GUARD;n_natRaw;n_zeroRaw;n_succRaw;
   SOURCE_NAT_IND_INFO;SOURCE_NAT_ZERO_INFO;SOURCE_NAT_SUCC_INFO;SOURCE_MONO_TYPE;cv_lparams;cv_type;n_natT]);;
let SOURCE_BUILTIN_STATE = new_definition
 `source_builtinState S cval env <=> GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\ source_reduceInvariant S cval env /\
   source_structureLaws S cval env /\ source_builtinRecursors S cval env /\ source_natLitSupported env`;;
let SOURCE_BUILTIN_STATE_KNOT = prove
 (`!S cval env phi. SetTheory S /\ source_builtinState S cval env ==>
   !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN MESON_TAC[SOURCE_BUILTIN_KNOT]);;
let SOURCE_BUILTIN_STATE_CORE = prove
 (`!S cval env phi mode. SetTheory S /\ source_builtinState S cval env /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_core mode)`,
  REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN MESON_TAC[SOURCE_BUILTIN_CORE]);;
let SOURCE_BUILTIN_STATE_NAT = prove
 (`!S cval out. SetTheory S /\ source_checkBasis Env_empty BasisNat=INR out ==>
   source_builtinState S(source_basisReading BasisNat S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_FROM_EMPTY];
    ASM_MESON_TAC[SOURCE_BASIS_SCOPE_EMPTY];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_NATIVE;SOURCE_GRADED_EMPTY;SOURCE_NAT_CERTIFIED_EMPTY;SOURCE_WF_CERTIFIED_EMPTY];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_NATIVE;SOURCE_GRADED_EMPTY;SOURCE_NAT_CERTIFIED_EMPTY;SOURCE_WF_CERTIFIED_EMPTY];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_REDUCE;SOURCE_GRADED_EMPTY;SOURCE_REDUCE_INVARIANT_EMPTY];
    ASM_MESON_TAC[SOURCE_STRUCTURE_LAWS_BASIS;SOURCE_STRUCTURE_LAWS_EMPTY];
    ASM_MESON_TAC[SOURCE_BUILTIN_RECURSORS_BASIS;SOURCE_BUILTIN_RECURSORS_EMPTY];
    ASM_MESON_TAC[SOURCE_NAT_INTERPRETATION_SUPPORTED;SOURCE_BASIS_OWN_NAT]]);;
let SOURCE_BUILTIN_STATE_BASIS = prove
 (`!kind S cval env out. SetTheory S /\ source_builtinState S cval env /\ source_checkBasis env kind=INR out ==>
   source_builtinState S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_GRADED];
    ASM_MESON_TAC[SOURCE_BASIS_SCOPE];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_NATIVE];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_NATIVE];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_REDUCE];
    ASM_MESON_TAC[SOURCE_STRUCTURE_LAWS_BASIS];
    ASM_MESON_TAC[SOURCE_BUILTIN_RECURSORS_BASIS];
    MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_LOOKUP_GROWTH]]);;
let source_builtin_state_theorems = [
 "SOURCE_NAT_INTERPRETATION_SUPPORTED",SOURCE_NAT_INTERPRETATION_SUPPORTED;
 "SOURCE_BUILTIN_STATE_KNOT",SOURCE_BUILTIN_STATE_KNOT;
 "SOURCE_BUILTIN_STATE_CORE",SOURCE_BUILTIN_STATE_CORE;
 "SOURCE_BUILTIN_STATE_NAT",SOURCE_BUILTIN_STATE_NAT;
 "SOURCE_BUILTIN_STATE_BASIS",SOURCE_BUILTIN_STATE_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN STATE VERIFIED] %s\n%!" name)source_builtin_state_theorems;;
