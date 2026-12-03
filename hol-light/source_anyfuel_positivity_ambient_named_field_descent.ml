(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_ambient_named_deeper_descent;;
open Source_anyfuel_prefix;;
open Source_positivity_named_field_descent;;
open Source_positivity_readback_context;;

let SOURCE_ANYFUEL_POS_AMBIENT_NAMED_FIELD_DESCENT = prove
 (`!S env cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows initial dt target b t D sigma X G prog parentUs ds grp psi params rho candidate ys hi n us leaf N m value.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   t=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   source_posFieldLeaf ctx(source_posGroupStack ctx prog parentUs ds grp)leaf(source_posKids t) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(source_posGroupStack ctx prog parentUs ds grp)))leaf /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(source_posLevels blocks current rows phi b))(source_lfpWidth D)
    (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma))X /\
   prog=source_posAnc t /\ parentUs=source_keyLevels(source_posKey t) /\
   ds=source_keyArgs(source_posKey t) /\ grp=source_posGroup t /\
   psi=source_posLevels blocks current rows phi b /\
   params=source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH prog))ds sigma /\
   rho=source_consValues(source_lfpGroupValues S D psi params X grp)sigma /\ candidate=source_consValues ys rho /\
   hi=source_hiAt ctx(LENGTH prog)+LENGTH grp /\
   getAppFn leaf=EConst n us /\
   N=source_storedDatum(APPEND blocks[current])n /\ m=source_lfpMember N n /\
   source_framedTypeAt S cval env phi candidate(hi+LENGTH ys)leaf /\
   st_mem S value(interp S cval env(source_readAt(hi+LENGTH ys)leaf)phi candidate) ==>
   ?u np child tau keyframe.
    source_posOcc u=source_posGroupStack ctx prog parentUs ds grp /\
    source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf)) /\
    (?cs ni ty. source_nestContainer ctx n=SOME(np,cs) /\ LENGTH(getAppArgs leaf)=np+ni /\
     source_nestInstType ctx hi(SourceNestKey n us(source_take np(getAppArgs leaf)))=INR(ni,ty)) /\
    b<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posIndexedNode rows child=u /\ source_posParent rows child=b /\
    source_posDepth roots rows b<source_posDepth roots rows child /\
    source_posDatum blocks current rows child=N /\
    source_posLevels blocks current rows phi child=Level_substFn phi(source_lfpLparams N)us /\
    tau=(if source_posAnc u=[] then source_dropFrame(LENGTH prog)sigma else rho) /\
    keyframe=source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc u)))
     (source_keyArgs(source_posKey u))tau /\
    source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
      (source_lfpIndexSpace S D psi(source_posTrueFrame S cval env phi ctx rows initial dt target b))X)keyframe /\
    m<source_lfpWidth N /\ source_lfpParamSat S N(Level_substFn phi(source_lfpLparams N)us)keyframe /\
    st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
     (MAP(\a. interp S cval env(source_readAt(hi+LENGTH ys)a)phi candidate)(source_drop np(getAppArgs leaf))))
     (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)keyframe m) /\
    st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
     (MAP(\a. interp S cval env(source_readAt(hi+LENGTH ys)a)phi candidate)(source_drop np(getAppArgs leaf))))
     (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)
      (source_posTrueFrame S cval env phi ctx rows initial dt target child)m) /\
    st_mem S value(st_app S(source_lfpCarrier S N(Level_substFn phi(source_lfpLparams N)us)keyframe m)
     (source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
      (MAP(\a. interp S cval env(source_readAt(hi+LENGTH ys)a)phi candidate)(source_drop np(getAppArgs leaf)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`ctx:source_nest_ctx`;
   `source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list)`;`leaf:kexpr`;`source_posKids t`;`n:kname`;`us:klevel list`]
   SOURCE_POS_NAMED_LEAF_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `cs:(constant_val#num)list`
    (X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:source_pos_tree` STRIP_ASSUME_TAC)))))] THEN
  FIRST_ASSUM(fun th -> let l,_=dest_eq(concl th) in let h,_=strip_comb l in
   if fst(dest_const h)="source_nestInstType" then
    ASSUME_TAC(REWRITE_RULE[SOURCE_POS_GROUP_STACK_HI;
     GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)`)]th)
   else failwith "actual container instance") THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rootPhi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`initial:num->V`;`dt:num`;
   `target:num->V`;`b:num`;`u:source_pos_tree`;`t:source_pos_tree`;`D:source_lfp_datum`;`sigma:num->V`;
   `X:num->V`;`G:num->num->V->V->bool`;`prog:source_nest_hole list`;`parentUs:klevel list`;`ds:kexpr list`;
   `grp:(kname#kexpr)list`;`psi:kname->num`;`params:num->V`;`rho:num->V`;`candidate:num->V`;`ys:V list`;
   `hi:num`;`n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`;`leaf:kexpr`;
   `N:source_lfp_datum`;`m:num`;`value:V`]SOURCE_ANYFUEL_POS_AMBIENT_NAMED_DEEPER_DESCENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `child:num`(X_CHOOSE_THEN `tau:num->V`(X_CHOOSE_THEN `keyframe:num->V` STRIP_ASSUME_TAC))) THEN
   MAP_EVERY EXISTS_TAC[`u:source_pos_tree`;`np:num`;`child:num`;`tau:num->V`;`keyframe:num->V`] THEN
   REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   MAP_EVERY EXISTS_TAC[`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_anyfuel_positivity_ambient_named_field_descent_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_NAMED_FIELD_DESCENT",SOURCE_ANYFUEL_POS_AMBIENT_NAMED_FIELD_DESCENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_named_field_descent_theorems;;
