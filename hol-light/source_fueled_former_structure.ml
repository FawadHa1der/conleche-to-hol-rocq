(* Arbitrary-fuel variant; syntactic prefix shape is derived by the actual
   mixed-fuel run induction. The original fixed-fuel source is unchanged. *)
(* All structure services for actual recursive and nonrecursive temporary former values
   follow from accepted source stages and the previous environment's laws. *)
open Con_leche;;
open Source_accepted_former_eta;;
open Source_accepted_structural;;
open Source_nonrecursive_former_install;;
open Source_structure_invariant;;
open Source_recursive_former_structure;;
open Source_fueled_core;;
open Source_fueled_scopes;;
open Source_fueled_recursive_former_units;;
open Source_former_projection_install;;
let SOURCE_FUELED_ACTUAL_FORMERS_STRUCTURE = prove
 (`!S cval r base p isRec out cvs p1 ctx hs cr css sorts mode fuel outs st iws.
   SetTheory S /\ source_structureLaws S cval(source_flattenEnv base) /\
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode fuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_structureLaws S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCTURE_LAWS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_projectionNames out /\
    source_projectionTypes S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out /\
    source_projectionFields S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_PROJECTION_LAWS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_etaValues S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_ETA_VALUES THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`cr:source_calls`;
      `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_unitTypes S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FUELED_ACTUAL_FORMERS_UNIT_TYPES THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`fuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FORMERS_PROJECTION_SCOPE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]);;
let source_fueled_former_structure_theorems=["SOURCE_FUELED_ACTUAL_FORMERS_STRUCTURE",SOURCE_FUELED_ACTUAL_FORMERS_STRUCTURE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FUELED RECURSIVE FORMER STRUCTURE VERIFIED] %s\n%!" name)source_fueled_former_structure_theorems;;
