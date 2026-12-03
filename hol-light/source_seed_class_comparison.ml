(* Each actual bounded class seed compares successfully with its source
   class after root readback. The proof follows the executed syntactic
   fast path; no semantic-to-execution converse is assumed. *)
open Con_leche;;
open Source_seed_argument_roundtrip;;
open Source_target_comparison_reflexive;;
open Source_nest_root;;
open Source_nest_records;;
let SOURCE_SEED_CLASS_COMPARISON = prove
 (`!r env p tys pfvs ctx holes name us ds np.
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH pfvs /\
     source_fvarRange e<=source_ctxNumParams ctx)ds ==>
   source_targetClassMatch r env p tys pfvs us ds
    (source_keyLevels(FST(source_nestSeedOf ctx holes name us ds np)))
    (MAP(source_replaceFVars(source_nestHoleImg ctx[]))(source_keyArgs(FST(source_nestSeedOf ctx holes name us ds np))))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_keyLevels(FST(source_nestSeedOf ctx holes name us ds np))=us` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_SEED_OF;FST;SOURCE_KEYLEVELS];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_keyLevels(FST(source_nestSeedOf ctx holes name us ds np))=us`] THEN
  MATCH_MP_TAC SOURCE_TARGET_CLASS_ERASED_REFL THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM];
    MATCH_MP_TAC SOURCE_SEED_RESTORED_ARGUMENTS THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_seed_class_comparison_theorems=["SOURCE_SEED_CLASS_COMPARISON",SOURCE_SEED_CLASS_COMPARISON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEED CLASS COMPARISON VERIFIED] %s\n%!" name)source_seed_class_comparison_theorems;;
