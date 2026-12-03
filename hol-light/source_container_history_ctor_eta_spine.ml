(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* The exact runtime argument spine uses the checked parameter and field
   counts; no additional split or semantic field hypothesis is required. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_ctor_installed_eta;;
open Source_rule_split;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_SPINE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first m former reading installed phi us vs args params major.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   reading=source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts /\ installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out /\
   source_nthOption cvs m=SOME former /\ caps_eta(source_blockCapsAt p1 m isRec) /\ uc_equivList us vs=SOME T /\
   LENGTH args=caps_etaParams(source_blockCapsAt p1 m isRec)+caps_etaFields(source_blockCapsAt p1 m isRec) /\ LENGTH params=caps_etaParams(source_blockCapsAt p1 m isRec) /\
   spine_slots S(source_projectionHead S reading installed phi(caps_etaCtor(source_blockCapsAt p1 m isRec))us)args /\ ~(spine_apps S(source_projectionHead S reading installed phi(caps_etaCtor(source_blockCapsAt p1 m isRec))us)args=st_pt S) /\
   spine_slots S(source_projectionHead S reading installed phi(cv_name former)vs)params /\ st_IsTy S(spine_apps S(source_projectionHead S reading installed phi(cv_name former)vs)params) /\
   st_mem S major(spine_apps S(source_projectionHead S reading installed phi(cv_name former)vs)params) /\ ~(major=st_pt S) /\
   ALL2(source_weakEq S)(rule_take(caps_etaParams(source_blockCapsAt p1 m isRec))args)params /\
   ALL2(source_weakEq S)(rule_drop(caps_etaParams(source_blockCapsAt p1 m isRec))args)(MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields(source_blockCapsAt p1 m isRec)))) ==>
   spine_apps S(source_projectionHead S reading installed phi(caps_etaCtor(source_blockCapsAt p1 m isRec))us)args=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(rule_take(caps_etaParams(source_blockCapsAt p1 m isRec))(args:V list))=caps_etaParams(source_blockCapsAt p1 m isRec) /\
    LENGTH(rule_drop(caps_etaParams(source_blockCapsAt p1 m isRec))(args:V list))=caps_etaFields(source_blockCapsAt p1 m isRec) /\
    APPEND(rule_take(caps_etaParams(source_blockCapsAt p1 m isRec))args)(rule_drop(caps_etaParams(source_blockCapsAt p1 m isRec))args)=args` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RULE_SPLIT_COUNTS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`m:num`;`former:constant_val`;
    `reading:kname->(kname->num)->V`;`installed:kenv`;`phi:kname->num`;`us:klevel list`;`vs:klevel list`;
    `rule_take(caps_etaParams(source_blockCapsAt p1 m isRec))(args:V list)`;`params:V list`;`rule_drop(caps_etaParams(source_blockCapsAt p1 m isRec))(args:V list)`;`major:V`]
    SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_container_history_ctor_eta_spine_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_SPINE",SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR ETA SPINE VERIFIED] %s\n%!" name)source_container_history_ctor_eta_spine_theorems;;
