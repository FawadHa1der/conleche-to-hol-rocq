(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Constructor installation retains the native arithmetic, compiler
   identity and primitive recursor services supplied by the prior state. *)
open Con_leche;;
open Source_container_history_services;;
open Source_block_shape;;
open Source_ctor_installed_model;;
open Source_ctor_installer_fresh;;
open Source_ctor_model_fold;;
open Source_ctor_native_install;;
open Source_former_builtin_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_ctor_assignment_ready;;
open Source_container_history_nonrecursive_formers;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_ctor_builtin_install;;
let SOURCE_CONTAINER_HISTORY_CTORS_CERTIFICATES = prove
 (`!cs S env cval w i np.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(MAP FST cs) /\
   source_formersReady S env cval w i(MAP FST cs) /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_reduceInvariant S cval env /\ source_containerRecursorHistoryState S cval env /\ source_natGuarded env ==>
   source_natCertified S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env) /\ source_wfCertified S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env) /\
   source_reduceInvariant S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env) /\ source_containerRecursorHistoryState S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env) /\ source_natGuarded(source_consSumCtors np cs env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTORS_NATIVE_CERTIFICATES];
    ASM_MESON_TAC[SOURCE_CTORS_NATIVE_CERTIFICATES];
    MATCH_MP_TAC SOURCE_CTORS_REDUCE_INVARIANT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CONTAINER_CTORS_RECURSOR_HISTORY THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CTORS_NAT_GUARDED THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_FORMERS_READY_NAMES THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`w:num->constant_val->(kname->num)->V`;`i:num`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_CERTIFICATES = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first ==>
   source_natCertified S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)(source_consBlockCtors(source_bs_nP p1)css out) /\ source_wfCertified S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)(source_consBlockCtors(source_bs_nP p1)css out) /\
   source_reduceInvariant S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)(source_consBlockCtors(source_bs_nP p1)css out) /\ source_containerRecursorHistoryState S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)(source_consBlockCtors(source_bs_nP p1)css out) /\ source_natGuarded(source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`rootst:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_CORE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_consBlockCtors(source_bs_nP p1)css out=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;SOURCE_BLOCK_ALL_CTORS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECORDED_CTOR_READINGS] THEN MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_CTORS_CERTIFICATES THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)
    (\i cv. source_recordedCtorValue S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv)0
    (MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CTOR_ASSIGNMENT_READY THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`rootst:source_nest_state`;`first:constant_val`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out` THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE] THEN MESON_TAC[]);;
let source_container_history_ctor_capabilities_theorems=[
 "SOURCE_CONTAINER_HISTORY_CTORS_CERTIFICATES",SOURCE_CONTAINER_HISTORY_CTORS_CERTIFICATES;
 "SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_CERTIFICATES",SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_CERTIFICATES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR CAPABILITIES VERIFIED] %s\n%!" name)source_container_history_ctor_capabilities_theorems;;
