(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_resolution_fold_services;;
open Source_anyfuel_literal_prior;;
open Source_anyfuel_prefix;;
open Source_anyfuel_resolution_root;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_field_names;;
open Source_container_history_nonrecursive_field_bounds;;
open Source_container_history_resolution_fold_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_literal_prior;;
open Source_quick;;
open Source_resolution_fields;;
open Source_resolution_root;;
open Source_resolution_semantic_rows;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st.
   source_containerHistoryState S cval(source_flattenEnv base) /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionProjections(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionInstalledHeads(source_flattenEnv base)(source_flattenEnv base)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];ALL_TAC] THEN
  SUBGOAL_THEN `!cs:(constant_val#num)list. !c:constant_val#num. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved(source_flattenEnv base))(FST(source_piBinders(cv_type(FST c))))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_CTOR_LITERALS_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`;`out:kenv`;`source_zip(source_bs_members p1)(cvs:constant_val list)`;`sorts:((klevel list)list)list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_NONREC_ROOT_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;`source_pureKnot mode anyFuel`;`sorts:((klevel list)list)list`;
    `mode:source_mode`;`anyFuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE]);;
let source_anyfuel_container_history_accepted_field_names_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_field_names_theorems;;
