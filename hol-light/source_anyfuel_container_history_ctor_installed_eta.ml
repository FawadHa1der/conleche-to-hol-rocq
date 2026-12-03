(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_ctor_eta_runtime;;
open Source_anyfuel_prefix;;
open Source_block_formers;;
open Source_block_telescope;;
open Source_container_ctor_history_install;;
open Source_container_history_ctor_eta_runtime;;
open Source_container_history_ctor_installed_eta;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_accepted_calls;;
open Source_ctor_entry_unique;;
open Source_ctor_eta_records;;
open Source_ctor_former_runtime;;
open Source_ctor_installer_fresh;;
open Source_ctor_universe_values;;
open Source_field_checked;;
open Source_projected_member_metadata;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first m former reading installed phi us vs values params xs major.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   reading=source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts /\ installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out /\
   source_nthOption cvs m=SOME former /\ caps_eta(source_blockCapsAt p1 m isRec) /\ uc_equivList us vs=SOME T /\
   LENGTH values=caps_etaParams(source_blockCapsAt p1 m isRec) /\ LENGTH params=caps_etaParams(source_blockCapsAt p1 m isRec) /\ LENGTH xs=caps_etaFields(source_blockCapsAt p1 m isRec) /\
   spine_slots S(source_projectionHead S reading installed phi(caps_etaCtor(source_blockCapsAt p1 m isRec))us)(APPEND values xs) /\ ~(spine_apps S(source_projectionHead S reading installed phi(caps_etaCtor(source_blockCapsAt p1 m isRec))us)(APPEND values xs)=st_pt S) /\
   spine_slots S(source_projectionHead S reading installed phi(cv_name former)vs)params /\ st_IsTy S(spine_apps S(source_projectionHead S reading installed phi(cv_name former)vs)params) /\
   st_mem S major(spine_apps S(source_projectionHead S reading installed phi(cv_name former)vs)params) /\ ~(major=st_pt S) /\
   ALL2(source_weakEq S)values params /\
   ALL2(source_weakEq S)xs(MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields(source_blockCapsAt p1 m isRec)))) ==>
   spine_apps S(source_projectionHead S reading installed phi(caps_etaCtor(source_blockCapsAt p1 m isRec))us)(APPEND values xs)=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
    `allouts:((source_nest_kind list#kexpr)list)list`;`rootst:source_nest_state`;`m:num`;`former:constant_val`]SOURCE_ACCEPTED_ETA_RECORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `ks:source_nest_kind list`
      (X_CHOOSE_THEN `closed:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `source_allCtors p1=source_allCtors p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=cv_lparams former` ASSUME_TAC THENL
   [SUBGOAL_THEN `cv_lparams cv=source_ctxLps ctx /\ cv_lparams former=source_ctxLps ctx` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LEVELS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
         `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;`m:num`;`0`;`nf:num`] THEN
        ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS];
        MATCH_MP_TAC SOURCE_ACCEPTED_MEMBER_LEVELS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
         `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]];
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `Level_substFn phi(cv_lparams former)vs=Level_substFn phi(cv_lparams cv)us` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_EQUIV_SUBST_FUNCTION];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionHead S reading installed phi(cv_name cv)us=
    source_namedRecordedCtor S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf 0 closed(Level_substFn phi(cv_lparams cv)us)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;
      `source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs`;`out:kenv`;`ctx:source_nest_ctx`;
      `iws:(kname->num)->num->num`;`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `cv:constant_val`;`nf:num`;`phi:kname->num`;`us:klevel list`;`m:num`;`0`;`closed:kexpr`]SOURCE_INSTALLED_CTOR_EXACT_HEAD) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionHead S reading installed phi(cv_name former)vs=
    source_namedFormer S cval(source_flattenEnv base)ctx former iws(source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m(Level_substFn phi(cv_lparams cv)us)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;
      `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`source_pureKnot mode anyFuel`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`iws:(kname->num)->num->num`;
      `allouts:((source_nest_kind list#kexpr)list)list`;`m:num`;`former:constant_val`;`phi:kname->num`;`vs:klevel list`]
      SOURCE_ACCEPTED_INSTALLED_FORMER_HEAD) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`m:num`;`cv:constant_val`;`nf:num`;
    `former:constant_val`;`closed:kexpr`;`phi:kname->num`;`us:klevel list`;`values:V list`;`params:V list`;`xs:V list`;`major:V`]
    SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NAMED_CTOR_ETA) THEN
  ANTS_TAC THENL
   [(fun ((asl,w)as goal) ->
      let exact_heads=[
       ASSUME `caps_etaCtor(source_blockCapsAt p1 m isRec)=cv_name cv`;
       ASSUME `caps_etaParams(source_blockCapsAt p1 m isRec)=source_ctxNumParams ctx`;
       ASSUME `caps_etaFields(source_blockCapsAt p1 m isRec)=nf`;
       ASSUME `source_ms_ctors(source_blockMemberAt p1 m)=[cv,nf]`;
       SOURCE_NTH_OPTION_CONS;
       ASSUME `source_projectionHead S reading installed phi(cv_name cv)us=
        source_namedRecordedCtor S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)
         out ctx iws p1 allouts cv nf 0 closed(Level_substFn phi(cv_lparams cv)us)`;
       ASSUME `source_projectionHead S reading installed phi(cv_name former)vs=
        source_namedFormer S cval(source_flattenEnv base)ctx former iws(source_recordedFields ctx p1 allouts)
         (source_recordedResults ctx p1 allouts)m(Level_substFn phi(cv_lparams cv)us)`] in
      (MAP_EVERY ASSUME_TAC(List.map(fun(_,th)->REWRITE_RULE exact_heads th)asl) THEN
       ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS])goal);
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[
      GSYM(ASSUME `reading=source_recordedCtorReadings S cval(source_flattenEnv base)
       (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts`);
      GSYM(ASSUME `installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out`)] THEN
      REWRITE_TAC[ASSUME `caps_etaCtor(source_blockCapsAt p1 m isRec)=cv_name cv`;
      ASSUME `source_projectionHead S reading installed phi(cv_name cv)us=
       source_namedRecordedCtor S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)
        out ctx iws p1 allouts cv nf 0 closed(Level_substFn phi(cv_lparams cv)us)`] THEN ACCEPT_TAC th)]);;
let source_anyfuel_container_history_ctor_installed_eta_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_ctor_installed_eta_theorems;;
