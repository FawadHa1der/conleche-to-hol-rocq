(* The actual named leaf queries and accepted node certificate discharge
   every stored-record and arity input of the descendant carrier reading. *)
open Con_leche;;
open Source_positivity_named_leaf_metadata;;
open Source_positivity_named_descendant;;
open Source_positivity_node_frames;;
open Source_positivity_binding_goal;;
open Source_positivity_readback_context;;
open Source_hole_binding_scope;;
let SOURCE_POS_KEY_OCCURRENCE_FRAMES = prove
 (`!r env ctx base u. source_posNodeFrame r env ctx u /\ source_posNodeBindings ctx base u ==>
   ALL(source_frame(source_hiAt ctx(LENGTH(source_posOcc u))))(source_keyArgs(source_posKey u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(source_posAnc u))<=source_hiAt ctx(LENGTH(source_posOcc u))` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_posAnc u=source_posOcc u \/ source_posAnc u=[]` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_NODE_FRAME];
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[LE_REFL;SOURCE_HI_AT;LENGTH;ADD_CLAUSES;ADD_ASSOC;LE_ADD]];ALL_TAC] THEN
  MP_TAC(CONJUNCT2(REWRITE_RULE[SOURCE_POS_NODE_BINDINGS](ASSUME `source_posNodeBindings ctx base u`))) THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `source_hiAt ctx(LENGTH(source_posAnc u))` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_POS_EXECUTED_NAMED_DESCENDANT = prove
 (`!S env cval phi blocks current r ctx base prog parentUs us ds grp D psi params X sigma u
    n np cs ni ty leaf N m ys rho candidate hi tau keyframe.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerState S env cval(APPEND blocks[current]) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\
   source_posNodeFrame r env ctx u /\ source_posNodeBindings ctx base u /\ ~MEM n(source_ctxNames ctx) /\
   source_posOcc u=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list) /\
   source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf)) /\
   getAppFn leaf=EConst n us /\ source_nestContainer ctx n=SOME(np,cs) /\ LENGTH(getAppArgs leaf)=np+ni /\
   source_nestInstType ctx hi(SourceNestKey n us(source_take np(getAppArgs leaf)))=INR(ni,ty) /\
   N=source_storedDatum(APPEND blocks[current])n /\ m=source_lfpMember N n /\
   rho=source_consValues(source_lfpGroupValues S D psi params X grp)sigma /\ candidate=source_consValues ys rho /\
   hi=source_hiAt ctx(LENGTH prog)+LENGTH grp /\
   tau=(if source_posAnc u=[] then source_dropFrame(LENGTH prog)sigma else rho) /\
   keyframe=source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc u)))
    (source_keyArgs(source_posKey u))tau /\
   source_framedTypeAt S cval env phi candidate(hi+LENGTH ys)leaf ==>
   m<source_lfpWidth N /\ source_lfpParamSat S N(Level_substFn phi(source_lfpLparams N)us)keyframe /\
   st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
    (MAP(\a. interp S cval env(source_readAt(hi+LENGTH ys)a)phi candidate)(source_drop np(getAppArgs leaf))))
    (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)keyframe m) /\
   interp S cval env(source_readAt(hi+LENGTH ys)leaf)phi candidate=
    st_app S(source_lfpCarrier S N(Level_substFn phi(source_lfpLparams N)us)keyframe m)
     (source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
      (MAP(\a. interp S cval env(source_readAt(hi+LENGTH ys)a)phi candidate)(source_drop np(getAppArgs leaf))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
   `current:source_lfp_datum`;`r:source_calls`;`ctx:source_nest_ctx`;`u:source_pos_tree`;`n:kname`;`us:klevel list`;
   `np:num`;`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`;`hi:num`;`leaf:kexpr`;`N:source_lfp_datum`;`m:num`]
   SOURCE_POS_NAMED_LEAF_METADATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame hi)(source_take np(getAppArgs leaf))` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`base:kexpr list`;`u:source_pos_tree`]
     SOURCE_POS_KEY_OCCURRENCE_FRAMES) THEN
    ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI;SOURCE_KEYARGS];ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`N:source_lfp_datum`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
   `base:kexpr list`;`prog:source_nest_hole list`;`parentUs:klevel list`;`us:klevel list`;`ds:kexpr list`;
   `grp:(kname#kexpr)list`;`psi:kname->num`;`params:num->V`;`X:num->V`;`sigma:num->V`;`u:source_pos_tree`;
   `leaf:kexpr`;`np:num`;`ys:V list`;`rho:num->V`;`candidate:num->V`;`hi:num`;`tau:num->V`;`keyframe:num->V`]
   SOURCE_POS_NAMED_DESCENDANT_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]]);;
let source_positivity_executed_named_descendant_theorems=[
 "SOURCE_POS_KEY_OCCURRENCE_FRAMES",SOURCE_POS_KEY_OCCURRENCE_FRAMES;
 "SOURCE_POS_EXECUTED_NAMED_DESCENDANT",SOURCE_POS_EXECUTED_NAMED_DESCENDANT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXECUTED NAMED DESCENDANT VERIFIED] %s\n%!" name)source_positivity_executed_named_descendant_theorems;;
