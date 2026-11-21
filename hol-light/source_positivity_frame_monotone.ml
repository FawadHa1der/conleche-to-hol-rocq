(* The frame induction conclusion quantifies over every compatible stored
   block and every checked retained key context. No cache occurrence is
   selected or identified by this definition. *)
open Con_leche;;
open Source_positivity_frame_carrier_step;;
open Source_positivity_monotone_constructors;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_frame_origin;;
open Source_positivity_group_prefix;;
open Source_stored_group_selection;;
open Source_positivity_tree;;
let SOURCE_POS_FRAME_MONO = new_definition
 `source_posFrameMono S cval env phi ctx prog us ds grp <=>
   !D hi rel. source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(source_frame hi)ds /\ source_lfpKeyContext S D env cval phi us ds hi rel /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_posMonoContext S ctx prog hi rel ==>
   !rho rho'. rel rho rho' ==>
   c_tupleLe(st_core S)(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))`;;
let SOURCE_POS_FRAME_MONO_RULE = prove
 (`!S cval env phi r ctx prog us ds grp n cty cs.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_posGroupInstances ctx prog us ds grp /\
   source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
   (!cv nf. MEM(cv,nf)cs ==>
    source_posCtorMono S cval env phi r ctx(source_posGroupStack ctx prog us ds grp)
     (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cv nf) ==>
   source_posFrameMono S cval env phi ctx prog us ds grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_FRAME_MONO] THEN
  MAP_EVERY X_GEN_TAC[`D:source_lfp_datum`;`hi:num`;`rel:(num->V)->(num->V)->bool`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`)]) THEN
  SUBGOAL_THEN `source_nthOption(grp:(kname#kexpr)list)0=SOME(n,cty) /\ MEM n(MAP FST grp)`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
     `n:kname`;`cty:kexpr`;`grp:(kname#kexpr)list`]SOURCE_POS_GROUP_HEAD) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(n:kname)(source_lfpNames D)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ni. source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,cty)`
   (X_CHOOSE_TAC `ni:num`) THENL
   [UNDISCH_TAC `source_posGroupInstances ctx prog us ds grp` THEN REWRITE_TAC[SOURCE_POS_GROUP_INSTANCES] THEN
    DISCH_THEN(MP_TAC o SPEC `(n:kname,cty:kexpr)`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ASM_REWRITE_TAC[FST;SND] THEN
     MESON_TAC[ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
   `grp:(kname#kexpr)list`;`n:kname`;`source_lfpMember D n`;`ni:num`;`cty:kexpr`;`source_nestFrameMates ctx n`;
   `cs:(constant_val#num)list`;`rel:(num->V)->(num->V)->bool`]SOURCE_POS_FRAME_CARRIER_STEP) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ACCEPT_TAC(ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`));;
let SOURCE_POS_EMPTY_FRAME_MONO = prove
 (`!S cval env phi r ctx prog us ds grp.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_posInstDeriv r env ctx(SourcePosFrame prog us ds grp)[] ==>
   source_posFrameMono S cval env phi ctx prog us ds grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posGroupInstances ctx prog us ds grp` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_INST_FRAME_GROUP];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`[]:source_pos_tree list`]SOURCE_POS_FRAME_ORIGIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_POS_INST_DERIV_FORGET];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `cty:kexpr`(X_CHOOSE_THEN `cs:(constant_val#num)list`
    (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC SOURCE_POS_FRAME_MONO_RULE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`n:kname`;`cty:kexpr`;`cs:(constant_val#num)list`] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_POS_EMPTY_CTORS_MONO THEN EXISTS_TAC `cs:(constant_val#num)list` THEN ASM_REWRITE_TAC[]);;
let source_positivity_frame_monotone_theorems=[
 "SOURCE_POS_FRAME_MONO_RULE",SOURCE_POS_FRAME_MONO_RULE;
 "SOURCE_POS_EMPTY_FRAME_MONO",SOURCE_POS_EMPTY_FRAME_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FRAME MONOTONE VERIFIED] %s\n%!" name)source_positivity_frame_monotone_theorems;;

