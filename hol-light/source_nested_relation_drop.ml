(* A local field relation descends to the actual retained key depth,
   carrying its occurrence point-freedom and exact non-hole agreement. *)
open Con_leche;;
open Source_nested_telescope_context;;
open Source_stored_key_agreement;;
open Source_recursive_frame_shift;;
let SOURCE_NESTED_RELATION_DROP = prove
 (`!S ctx w prog hi k rel. hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list)) /\
   source_nestedRelationFrame S ctx w prog(hi+k)rel ==>
   source_nestedRelationFrame S ctx w prog hi(source_dropRel k rel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DROP_REL_AGREES_OFF THEN ASM_MESON_TAC[];
    DISCH_TAC THEN REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_DROP_REL] THEN
    MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma0:num->V`] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho0:num->V` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY X_GEN_TAC[`i:num`;`vs:V list`] THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_DROP_FRAME] THEN
    SUBGOAL_THEN `source_occPtFree S(source_closedOccurrence ctx prog(hi+k))rel` MP_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[SOURCE_OCC_PT_FREE] THEN DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho0:num->V`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`i+k`;`vs:V list`]) THEN ANTS_TAC THENL
       [MATCH_MP_TAC SOURCE_CLOSED_OCCURRENCE_ADD THEN ASM_REWRITE_TAC[];REWRITE_TAC[]]];
    MATCH_MP_TAC SOURCE_DROP_REL_SYMM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DROP_REL_LEFT_REFL THEN ASM_REWRITE_TAC[]]);;
let source_nested_relation_drop_theorems=["SOURCE_NESTED_RELATION_DROP",SOURCE_NESTED_RELATION_DROP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED RELATION DROP VERIFIED] %s\n%!" name)source_nested_relation_drop_theorems;;
