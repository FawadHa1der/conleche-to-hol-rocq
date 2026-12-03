(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Actual recursive constructor values satisfy the executable installer. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_lfp_state;;
open Source_block_shape;;
open Source_ctor_checked_signatures;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_recursive_formers;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_ctor_assignment_ready;;
open Source_container_history_recursive_ctor_assignment;;
let SOURCE_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_READY = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\ source_nestUniform ctx css=INR T /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first ==>
   source_formersReady S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)
    (\i cv. source_recordedCtorValue S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv)0
    (MAP FST(source_allCtors p1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTORS_READY_CHECKED THEN EXISTS_TAC `source_core mode` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`rootst:source_nest_state`] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
    MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_core mode`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`]SOURCE_CHECKED_CTOR_SIGNATURES) THEN ASM_REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS];
    MAP_EVERY X_GEN_TAC[`cv:constant_val`;`phi:kname->num`;`rho:num->V`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `?nf. MEM(cv,nf)(source_allCtors p1)`(X_CHOOSE_TAC `nf:num`) THENL
     [UNDISCH_TAC `MEM(cv:constant_val)(MAP FST(source_allCtors p1))` THEN
      REWRITE_TAC[MEM_MAP;EXISTS_PAIR_THM;FST] THEN MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`cv:constant_val`;`nf:num`;`blocks:source_lfp_datum list`]
      SOURCE_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_MEMBER) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let source_container_history_recursive_ctor_ready_theorems=["SOURCE_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_READY",SOURCE_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE CTOR INSTALL VERIFIED] %s\n%!" name)source_container_history_recursive_ctor_ready_theorems;;
