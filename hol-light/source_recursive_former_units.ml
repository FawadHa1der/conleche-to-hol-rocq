(* Recursive former installation adds no unitlike capability.  The actual
   recursive flag therefore removes the nonrecursive-only restriction on
   temporary checker services, without asserting any LFP fixed-point law. *)
open Con_leche;;
open Source_nonrecursive_former_install;;
let SOURCE_RECURSIVE_FORMERS_NO_NEW_UNITS = prove
 (`!S cval env r p out cvs p1 ctx iws fields results.
   source_unitTypes S cval env /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p T=INR(out,cvs,p1) ==>
   source_unitTypes S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 T cvs 0 env /\ source_nameNodup(MAP cv_name cvs)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_FORMERS_UNIT_TYPES THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`j:num`;`cv:constant_val`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`0+j`;`T`] SOURCE_BLOCK_CAPS_UNITLIKE) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_FORMERS_UNIT_TYPES = prove
 (`!S cval ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st iws.
   SetTheory S /\ source_unitTypes S cval(source_flattenEnv base) /\
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_unitTypes S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `isRec:bool` THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_RECURSIVE_FORMERS_NO_NEW_UNITS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`p1:source_block_shape`] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_NONRECURSIVE_FORMERS_UNIT_TYPES THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_recursive_former_units_theorems = [
 "SOURCE_RECURSIVE_FORMERS_NO_NEW_UNITS",SOURCE_RECURSIVE_FORMERS_NO_NEW_UNITS;
 "SOURCE_ACTUAL_FORMERS_UNIT_TYPES",SOURCE_ACTUAL_FORMERS_UNIT_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE FORMER UNITS VERIFIED] %s\n%!" name)source_recursive_former_units_theorems;;
