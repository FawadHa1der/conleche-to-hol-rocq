(* Prior-supported normalized fields have the same support induction in
   the temporary former model and the original frozen model. *)
open Con_leche;;
open Source_nested_telescope_steps;;
open Source_resolution_fields;;
let SOURCE_RESOLVED_UNDER_BOTH = prove
 (`!S cval env next out phi rel A. source_retainedNames cval env next out /\ source_constsResolve env A ==>
   source_underBoth S next out phi rel A=source_underBoth S cval env phi rel A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM;SOURCE_UNDER_BOTH] THEN
  ASM_SIMP_TAC[SOURCE_RESOLVED_INTERP]);;
let SOURCE_RESOLVED_FIELD_ACC = prove
 (`!S cval env next out phi w q rel B A. source_retainedNames cval env next out /\ source_constsResolve env A ==>
   (source_fieldAcc S next out phi w q rel B A <=> source_fieldAcc S cval env phi w q rel B A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_ACC] THEN ASM_SIMP_TAC[SOURCE_RESOLVED_INTERP]);;
let SOURCE_RESOLVED_NESTED_STEPS = prove
 (`!nds S cval env next out phi ctx w prog d q rel.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)(source_readFields d nds) ==>
   (source_nestedTelescopeSteps S next out phi ctx w prog d nds q rel <=>
    source_nestedTelescopeSteps S cval env phi ctx w prog d nds q rel)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NESTED_TELESCOPE_STEPS];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "tail_transfer") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_READ_FIELDS;ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_underBoth S next out phi rel(source_readAt d h)=
    source_underBoth S cval env phi rel(source_readAt d h)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVED_UNDER_BOTH THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  USE_THEN "tail_transfer"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`w:num`;
    `prog:source_nest_hole list`;`SUC d`;`source_shiftOcc q`;`source_underBoth S cval env phi rel(source_readAt d h)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NESTED_TELESCOPE_STEPS] THEN
  ASM_SIMP_TAC[SOURCE_RESOLVED_FIELD_ACC]);;
let source_resolved_nested_steps_theorems=[
 "SOURCE_RESOLVED_UNDER_BOTH",SOURCE_RESOLVED_UNDER_BOTH;
 "SOURCE_RESOLVED_FIELD_ACC",SOURCE_RESOLVED_FIELD_ACC;
 "SOURCE_RESOLVED_NESTED_STEPS",SOURCE_RESOLVED_NESTED_STEPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESOLVED NESTED STEPS VERIFIED] %s\n%!" name)source_resolved_nested_steps_theorems;;
