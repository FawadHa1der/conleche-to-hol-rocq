(* Arbitrary-fuel variant; syntactic prefix shape is derived by the actual
   mixed-fuel run induction. The original fixed-fuel source is unchanged. *)
(* Recursive former installation adds no unitlike capability.  The actual
   recursive flag therefore removes the nonrecursive-only restriction on
   temporary checker services, without asserting any LFP fixed-point law. *)
open Con_leche;;
open Source_nonrecursive_former_install;;
open Source_recursive_former_units;;
open Source_fueled_core;;
open Source_fueled_scopes;;
open Source_fueled_nonrecursive_formers;;
let SOURCE_FUELED_ACTUAL_FORMERS_UNIT_TYPES = prove
 (`!S cval r base p isRec out cvs p1 ctx hs cr css sorts mode fuel outs st iws.
   SetTheory S /\ source_unitTypes S cval(source_flattenEnv base) /\
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode fuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_unitTypes S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `isRec:bool` THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_RECURSIVE_FORMERS_NO_NEW_UNITS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`p1:source_block_shape`] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_FUELED_NONRECURSIVE_FORMERS_UNIT_TYPES THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`fuel:num`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_fueled_recursive_former_units_theorems = [
 "SOURCE_FUELED_ACTUAL_FORMERS_UNIT_TYPES",SOURCE_FUELED_ACTUAL_FORMERS_UNIT_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FUELED RECURSIVE FORMER UNITS VERIFIED] %s\n%!" name)source_fueled_recursive_former_units_theorems;;
