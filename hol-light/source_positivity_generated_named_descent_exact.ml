(* The actual K.53 comparison and generated call arguments now feed
   the occurrence-sensitive deeper branch of the nested induction kit. *)
open Con_leche;;
open Source_positivity_named_field_descent_exact;;
open Source_positivity_generated_typed_leaf;;
open Source_positivity_readback_context;;
open Source_member_holes;;
open Source_hole_spines;;
open Source_hole_telescope;;
open Source_block_telescope;;
open Source_telescope_read;;
open Source_opened_placeholders;;
let SOURCE_POS_GENERATED_NAMED_DESCENT_EXACT = prove
 (`!S env cval phi mode blocks current ctx tbl base roots rows initial storedDt target0 b t D sigma X G
   prog parentUs ds grp psi params groupFrame leafCandidate allValues baseDepth n us leaf N m majorValue
   r stack d raw nf count fd rd k walked tele leafR field tail callName callLevels argVars result trueField argTarget
   fieldCandidate value before args.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerState S env cval(APPEND blocks[current]) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_core mode)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]storedDt target0) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   t=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   source_posFieldLeaf ctx(source_posGroupStack ctx prog parentUs ds grp)leaf(source_posKids t) /\
   source_posAdmissibleValues S cval env phi ctx base blocks current rows initial storedDt target0 b G sigma /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(source_posLevels blocks current rows phi b))(source_lfpWidth D)
    (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma))X /\
   prog=source_posAnc t /\ parentUs=source_keyLevels(source_posKey t) /\
   ds=source_keyArgs(source_posKey t) /\ grp=source_posGroup t /\
   psi=source_posLevels blocks current rows phi b /\
   params=source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH prog))ds sigma /\
   groupFrame=source_consValues(source_lfpGroupValues S D psi params X grp)sigma /\
   baseDepth=source_hiAt ctx(LENGTH prog)+LENGTH grp /\
   getAppFn leaf=EConst n us /\
   N=source_storedDatum(APPEND blocks[current])n /\ m=source_lfpMember N n /\
   stack=source_posGroupStack ctx prog parentUs ds grp /\ d=baseDepth+LENGTH before /\
   fieldCandidate=source_consValues before groupFrame /\ leafCandidate=source_consValues args fieldCandidate /\
   allValues=APPEND before args /\ majorValue=spine_apps S value args /\
   source_callsSound S cval env phi r /\ source_posOpenedPath r env ctx stack d raw nf count leaf /\
   source_framedTypeAt S cval env phi fieldCandidate d raw /\
   (!i h. source_nestHoleImg ctx stack i=SOME h ==> source_bvarBound h=0) /\
   source_partialImages S cval env phi(source_fieldOpenImages(source_nestHoleImg ctx stack)baseDepth fd)d rd trueField argTarget /\
   source_restoreRange d rd(source_fieldOpenImages(source_nestHoleImg ctx stack)baseDepth fd) /\
   source_stripPis k walked=SOME(tele,leafR) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages(source_nestHoleImg ctx stack)baseDepth fd)nf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\
   getAppFn tail=EConst callName callLevels /\ source_nestOcc(source_ctxNames ctx)0 0 tail /\
   source_openPisAtFvars k walked rd=SOME(argVars,result) /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack)))trueField fieldCandidate /\
   source_spineFit S cval env phi argTarget(source_readFields rd(MAP source_fvarTypeD argVars))args /\
   st_mem S value(interp S cval env(source_readAt d nf)phi fieldCandidate) ==>
   ?u np child tau keyframe.
    source_posOcc u=source_posGroupStack ctx prog parentUs ds grp /\
    source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf)) /\
    (?cs ni ty. source_nestContainer ctx n=SOME(np,cs) /\ LENGTH(getAppArgs leaf)=np+ni /\
     source_nestInstType ctx baseDepth(SourceNestKey n us(source_take np(getAppArgs leaf)))=INR(ni,ty)) /\
    b<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posIndexedNode rows child=u /\ source_posParent rows child=b /\
    source_posDepth roots rows b<source_posDepth roots rows child /\
    source_posDatum blocks current rows child=N /\
    source_posLevels blocks current rows phi child=Level_substFn phi(source_lfpLparams N)us /\
    tau=(if source_posAnc u=[] then source_dropFrame(LENGTH prog)sigma else groupFrame) /\
    keyframe=source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc u)))
     (source_keyArgs(source_posKey u))tau /\
    source_posNodeAdmissible S cval env phi ctx base blocks current rows initial storedDt target0 child
     (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
      (source_lfpIndexSpace S D psi(source_posTrueFrame S cval env phi ctx rows initial storedDt target0 b))X)keyframe /\
    m<source_lfpWidth N /\ source_lfpParamSat S N(Level_substFn phi(source_lfpLparams N)us)keyframe /\
    st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
     (MAP(\a. interp S cval env(source_readAt(baseDepth+LENGTH allValues)a)phi leafCandidate)(source_drop np(getAppArgs leaf))))
     (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)keyframe m) /\
    st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
     (MAP(\a. interp S cval env(source_readAt(baseDepth+LENGTH allValues)a)phi leafCandidate)(source_drop np(getAppArgs leaf))))
     (source_lfpIndexSpace S N(Level_substFn phi(source_lfpLparams N)us)
      (source_posTrueFrame S cval env phi ctx rows initial storedDt target0 child)m) /\
    st_mem S majorValue(st_app S(source_lfpCarrier S N(Level_substFn phi(source_lfpLparams N)us)keyframe m)
     (source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
      (MAP(\a. interp S cval env(source_readAt(baseDepth+LENGTH allValues)a)phi leafCandidate)(source_drop np(getAppArgs leaf)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posFieldLeaf ctx stack leaf(source_posKids t)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `stack=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list)`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(stack:source_nest_hole list))<=baseDepth /\ baseDepth<=d` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `d=baseDepth+LENGTH(before:V list)`;
     ASSUME `stack=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list)`;
     SOURCE_POS_GROUP_STACK_HI;
     GSYM(ASSUME `baseDepth=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)`);
     LE_REFL;LE_ADD];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`stack:source_nest_hole list`;`baseDepth:num`;`fd:num`;`d:num`;`raw:kexpr`;`nf:kexpr`;
   `count:num`;`leaf:kexpr`;`source_posKids t`;`rd:num`;`k:num`;`walked:kexpr`;`tele:kexpr list`;`leafR:kexpr`;
   `field:kexpr`;`tail:kexpr`;`callName:kname`;`callLevels:klevel list`;`argVars:kexpr list`;`result:kexpr`;
   `trueField:num->V`;`argTarget:num->V`;`fieldCandidate:num->V`;`value:V`;`args:V list`]
   SOURCE_POS_GENERATED_TYPED_LEAF) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(args:V list)=k` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_spineFit S cval env phi argTarget(source_readFields rd(MAP source_fvarTypeD argVars))args`) THEN
    MP_TAC(ASSUME `source_openPisAtFvars k walked rd=SOME(argVars,result)`) THEN
    MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi leafCandidate(baseDepth+LENGTH(allValues:V list))leaf /\
    st_mem S majorValue(interp S cval env(source_readAt(baseDepth+LENGTH(allValues:V list))leaf)phi leafCandidate)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `leafCandidate=source_consValues args fieldCandidate`;
     ASSUME `allValues=APPEND(before:V list)args`;LENGTH_APPEND;ASSUME `LENGTH(args:V list)=k`;
     ASSUME `majorValue=spine_apps S value args`;ADD_ASSOC] THEN
    CONJ_TAC THEN FIRST_ASSUM(fun th -> ACCEPT_TAC(REWRITE_RULE[ASSUME `d=baseDepth+LENGTH(before:V list)`;ADD_ASSOC]th));ALL_TAC] THEN
  SUBGOAL_THEN `leafCandidate=source_consValues allValues groupFrame` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `leafCandidate=source_consValues args fieldCandidate`;
     ASSUME `fieldCandidate=source_consValues before groupFrame`;ASSUME `allValues=APPEND(before:V list)args`;
     SOURCE_CONS_VALUES_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH(source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list))))leaf` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list)`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`initial:num->V`;`storedDt:num`;
   `target0:num->V`;`b:num`;`t:source_pos_tree`;`D:source_lfp_datum`;`sigma:num->V`;`X:num->V`;
   `G:num->num->V->V->bool`;`prog:source_nest_hole list`;`parentUs:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;
   `psi:kname->num`;`params:num->V`;`groupFrame:num->V`;`leafCandidate:num->V`;`allValues:V list`;`baseDepth:num`;
   `n:kname`;`us:klevel list`;`leaf:kexpr`;`N:source_lfp_datum`;`m:num`;`majorValue:V`]SOURCE_POS_NAMED_FIELD_DESCENT_EXACT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_positivity_generated_named_descent_exact_theorems=["SOURCE_POS_GENERATED_NAMED_DESCENT_EXACT",SOURCE_POS_GENERATED_NAMED_DESCENT_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GENERATED NAMED DESCENT EXACT VERIFIED] %s\n%!" name)source_positivity_generated_named_descent_exact_theorems;;
