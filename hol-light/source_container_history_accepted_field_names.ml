(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Accepted folds and literal guards supply all prior names of the actual
   stored constructor fields; no stored-name service is assumed here. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_resolution_fold_services;;
open Source_literal_prior;;
open Source_quick;;
open Source_resolution_fields;;
open Source_resolution_root;;
open Source_resolution_semantic_rows;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_nonrecursive_field_bounds;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st.
   source_containerHistoryState S cval(source_flattenEnv base) /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionProjections(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionInstalledHeads(source_flattenEnv base)(source_flattenEnv base)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];ALL_TAC] THEN
  SUBGOAL_THEN `!cs:(constant_val#num)list. !c:constant_val#num. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved(source_flattenEnv base))(FST(source_piBinders(cv_type(FST c))))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LITERALS_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_core mode`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`;`out:kenv`;`source_zip(source_bs_members p1)(cvs:constant_val list)`;`sorts:((klevel list)list)list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_NONREC_ROOT_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_core mode`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;`source_core mode`;`sorts:((klevel list)list)list`;
    `mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE]);;
let SOURCE_CONTAINER_HISTORY_CTOR_ROWS_BOUNDS_REFLECT = prove
 (`!S cval env next out phi rho w hi. !cs:(constant_val#num)list. !qs:(source_nest_kind list#kexpr)list. source_retainedNames cval env next out /\
   ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q)))cs qs /\
   ALL2(\c q. source_fieldBounds S next out phi rho w(source_readCtorFields hi(SND c)(SND q)))cs qs ==>
   ALL2(\c q. source_fieldBounds S cval env phi rho w(source_readCtorFields hi(SND c)(SND q)))cs qs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr.
    ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q)) /\
    source_fieldBounds S next out phi rho w(source_readCtorFields hi(SND c)(SND q))` THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVED_FIELD_BOUNDS];MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CONTAINER_HISTORY_ROOT_ROWS_BOUNDS_REFLECT = prove
 (`!S cval env next out phi rho w hi. !css:((constant_val#num)list)list. !outs:((source_nest_kind list#kexpr)list)list. source_retainedNames cval env next out /\
   ALL2(ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q))))css outs /\
   ALL2(ALL2(\c q. source_fieldBounds S next out phi rho w(source_readCtorFields hi(SND c)(SND q))))css outs ==>
   ALL2(ALL2(\c q. source_fieldBounds S cval env phi rho w(source_readCtorFields hi(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \qs:(source_nest_kind list#kexpr)list.
    ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q)))cs qs /\
    ALL2(\c q. source_fieldBounds S next out phi rho w(source_readCtorFields hi(SND c)(SND q)))cs qs` THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_CTOR_ROWS_BOUNDS_REFLECT];MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[ETA_AX]]);;
let source_container_history_accepted_field_names_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES",SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES;
 "SOURCE_CONTAINER_HISTORY_CTOR_ROWS_BOUNDS_REFLECT",SOURCE_CONTAINER_HISTORY_CTOR_ROWS_BOUNDS_REFLECT;
 "SOURCE_CONTAINER_HISTORY_ROOT_ROWS_BOUNDS_REFLECT",SOURCE_CONTAINER_HISTORY_ROOT_ROWS_BOUNDS_REFLECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED FIELD NAMES VERIFIED] %s\n%!" name)source_container_history_accepted_field_names_theorems;;
