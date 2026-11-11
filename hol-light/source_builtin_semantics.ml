(* Every recursive service is derived for the built-in recursor fragment.
   The remaining hypotheses are static installed model invariants, never
   semantic callbacks for individual checker executions. *)
open Con_leche;;
open Source_structure_services;;
open Source_structure_invariant;;
open Source_builtin_recursors;;
let SOURCE_BUILTIN_KNOT = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\ source_structureLaws S cval env /\
   source_builtinRecursors S cval env ==>
   !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCTURE_LAWS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_STRUCTURE_CERTIFIED_KNOT THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BUILTIN_IOTA THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_BUILTIN_CORE = prove
 (`!S cval env phi mode. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\ source_structureLaws S cval env /\
   source_builtinRecursors S cval env /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_core mode)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCTURE_LAWS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_STRUCTURE_CERTIFIED_CORE THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BUILTIN_IOTA THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_builtin_semantics_theorems = [
 "SOURCE_BUILTIN_KNOT",SOURCE_BUILTIN_KNOT;
 "SOURCE_BUILTIN_CORE",SOURCE_BUILTIN_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN SEMANTICS VERIFIED] %s\n%!" name)source_builtin_semantics_theorems;;
