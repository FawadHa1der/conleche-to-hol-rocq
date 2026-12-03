(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Graded_kernel;;
open Source_anyfuel_positivity_ambient_fixed_indices;;
open Source_anyfuel_prefix;;
open Source_hole_spines;;
open Source_hole_telescope;;
open Source_nest_records;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_root_descendant;;
open Source_positivity_ambient_values;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_expansion_executed_named_descendant;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_node_frames;;
open Source_positivity_owner_domain;;
open Source_positivity_selected_datum;;
open Source_positivity_tree;;
open Source_recursive_frame_shift;;
open Source_stored_group_values;;

let SOURCE_ANYFUEL_POS_AMBIENT_ROOT_NAMED_DESCENT = prove
 (`!S env cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows initial dt target u X G rho candidate ys hi n us np cs ni ty leaf N m value.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\
   rows=source_posAnnotateForest roots 1 0 /\ MEM u roots /\ source_posOcc u=[] /\
   source_lfpTableShape current /\ source_lfpWidth current=source_lfpMembers current /\
   source_posReadback S cval env phi ctx[]dt target=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   GSat S cval env(source_variableContext base)phi(source_lfpFrame S current rootPhi initial X) /\
   c_inTupleSpace(st_core S)(source_lfpLevel current rootPhi)(source_lfpWidth current)
    (source_lfpIndexSpace S current rootPhi initial)X /\
   rho=source_lfpFrame S current rootPhi initial X /\ candidate=source_consValues ys rho /\ hi=source_hiAt ctx 0 /\
   source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf)) /\
   getAppFn leaf=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
   source_nestContainer ctx n=SOME(np,cs) /\ LENGTH(getAppArgs leaf)=np+ni /\
   source_nestInstType ctx hi(SourceNestKey n us(source_take np(getAppArgs leaf)))=INR(ni,ty) /\
   N=source_storedDatum(APPEND blocks[current])n /\ m=source_lfpMember N n /\
   source_framedTypeAt S cval env phi candidate(hi+LENGTH(ys:V list))leaf /\
   st_mem S value(interp S cval env(source_readAt(hi+LENGTH(ys:V list))leaf)phi candidate) ==>
   ?child keyframe.
    0<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posIndexedNode rows child=u /\ source_posParent rows child=0 /\
    source_posDepth roots rows 0<source_posDepth roots rows child /\
    source_posAncestor rows child=[] /\ source_posAnc u=[] /\
    source_posDatum blocks current rows child=N /\
    source_posLevels blocks current rows phi child=Level_substFn phi(source_lfpLparams N)us /\
    keyframe=source_groupKeyFrame S cval env phi(source_hiAt ctx 0)(source_keyArgs(source_posKey u))rho /\
    source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X)keyframe /\
    m<source_lfpWidth N /\ source_lfpParamSat S N(Level_substFn phi(source_lfpLparams N)us)keyframe /\
    st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
     (MAP(\a. interp S cval env(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop np(getAppArgs leaf))))
     (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)keyframe m) /\
    st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
     (MAP(\a. interp S cval env(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop np(getAppArgs leaf))))
     (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)
      (source_posTrueFrame S cval env phi ctx rows initial dt target child)m) /\
    st_mem S value(st_app S(source_lfpCarrier S N(Level_substFn phi(source_lfpLparams N)us)keyframe m)
     (source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
      (MAP(\a. interp S cval env(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop np(getAppArgs leaf)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_posNodeFrame(source_pureKnot mode anyFuel)env ctx)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots`) THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rootPhi:kname->num`;`source_pureKnot mode anyFuel`;
   `ctx:source_nest_ctx`;`base:kexpr list`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`roots:source_pos_tree list`;
   `rows:(source_pos_tree#num#num)list`;`initial:num->V`;`dt:num`;`target:num->V`;`u:source_pos_tree`;
   `X:num->V`;`G:num->num->V->V->bool`]SOURCE_POS_AMBIENT_ROOT_DESCENDANT_ADMISSIBLE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `child:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(child=0) /\ 1<=child` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `0<child`) THEN MESON_TAC[LE_1;LT_NZ];ALL_TAC] THEN
  SUBGOAL_THEN `MEM u(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`roots:source_pos_tree list`;`child:num`]SOURCE_POS_INDEXED_NODE_MEMBER) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `rows=source_posAnnotateForest roots 1 0`);ASSUME `source_posIndexedNode rows child=u`]];ALL_TAC] THEN
  SUBGOAL_THEN `source_posPositiveContainerKey ctx u` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodeFrame(source_pureKnot mode anyFuel)env ctx u /\ source_posNodeBindings ctx base u` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots`) THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN
    MESON_TAC[ALL_MEM;ASSUME `MEM u(source_posForest roots)`];ALL_TAC] THEN
  ABBREV_TAC `keyframe=source_groupKeyFrame S cval env phi(source_hiAt ctx 0)(source_keyArgs(source_posKey u))rho` THEN
  FIRST_ASSUM(fun th -> let h,_=strip_comb(concl th) in
   if fst(dest_const h)="source_posAmbientNodeAdmissible" then
    ASSUME_TAC(REWRITE_RULE[GSYM(ASSUME `rho=source_lfpFrame S current rootPhi initial X`);
      ASSUME `source_groupKeyFrame S cval env phi(source_hiAt ctx 0)(source_keyArgs(source_posKey u))rho=keyframe`]th)
   else failwith "root node admissibility") THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`source_pureKnot mode anyFuel`;`ctx:source_nest_ctx`;`base:kexpr list`;
   `[]:source_nest_hole list`;`[]:klevel list`;`us:klevel list`;`[]:kexpr list`;`[]:(kname#kexpr)list`;
   `current:source_lfp_datum`;`rootPhi:kname->num`;`initial:num->V`;`X:num->V`;`rho:num->V`;`u:source_pos_tree`;
   `n:kname`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`;`leaf:kexpr`;`N:source_lfp_datum`;`m:num`;
   `ys:V list`;`rho:num->V`;`candidate:num->V`;`hi:num`;`rho:num->V`;`keyframe:num->V`]
   SOURCE_POS_EXPANSION_EXECUTED_NAMED_DESCENDANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC GEM_LEGACY THEN FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[ASSUME `source_posAnc u=[]`;ASSUME `source_posOcc u=[]`;
     SOURCE_POS_GROUP_STACK;SOURCE_LFP_GROUP_VALUES;SOURCE_CONS_VALUES;SOURCE_DROP_FRAME;
     MAP;REVERSE;APPEND;LENGTH;ADD_CLAUSES;ETA_AX] THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_posDatum blocks current rows child=N` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_DATUM;ASSUME `~(child=0)`;ASSUME `source_posIndexedNode rows child=u`;
     ASSUME `source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf))`;SOURCE_KEYNAME;
     GSYM(ASSUME `N=source_storedDatum(APPEND blocks[current])n`)];ALL_TAC] THEN
  SUBGOAL_THEN `source_posLevels blocks current rows phi child=Level_substFn phi(source_lfpLparams N)us` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_LEVELS;ASSUME `~(child=0)`;ASSUME `source_posDatum blocks current rows child=N`;
     ASSUME `source_posIndexedNode rows child=u`;
     ASSUME `source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf))`;SOURCE_KEYLEVELS];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S value(st_app S(source_lfpCarrier S N(Level_substFn phi(source_lfpLparams N)us)keyframe m)
     (source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
      (MAP(\a. interp S cval env(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop np(getAppArgs leaf)))))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> let l,_=dest_eq(concl th) in
     let h,_=strip_comb l in if fst(dest_const h)="interp" then ONCE_REWRITE_TAC[GSYM th] else failwith "leaf reading") THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rootPhi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`initial:num->V`;`dt:num`;
   `target:num->V`;`child:num`;
   `c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X`;
   `keyframe:num->V`]SOURCE_ANYFUEL_POS_AMBIENT_FIXED_INDICES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `m:num`)] THEN
  REWRITE_TAC[MATCH_MP(SPECL[`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
   `rows:(source_pos_tree#num#num)list`;`phi:kname->num`;`rootPhi:kname->num`;`child:num`]
   SOURCE_POS_AMBIENT_LEVELS_NONROOT)(ASSUME `~(child=0)`)] THEN
  REWRITE_TAC[ASSUME `source_posDatum blocks current rows child=N`;
   ASSUME `source_posLevels blocks current rows phi child=Level_substFn phi(source_lfpLparams N)us`] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(LABEL_TAC "fixed indices")] THEN
  SUBGOAL_THEN `st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
     (MAP(\a. interp S cval env(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop np(getAppArgs leaf))))
     (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)
      (source_posTrueFrame S cval env phi ctx rows initial dt target child)m)` ASSUME_TAC THENL
   [USE_THEN "fixed indices"(fun th->ONCE_REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`child:num`;`keyframe:num->V`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[]);;
let source_anyfuel_positivity_ambient_root_named_descent_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_ROOT_NAMED_DESCENT",SOURCE_ANYFUEL_POS_AMBIENT_ROOT_NAMED_DESCENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_root_named_descent_theorems;;
