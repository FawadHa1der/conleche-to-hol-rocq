(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_accepted_stored_lfp;;
open Source_anyfuel_prefix;;
open Source_anyfuel_recursive_contextual_ctor;;
open Source_constants;;
open Source_ctor_parameter_fit;;
open Source_ctor_return_guards;;
open Source_declaration_checks;;
open Source_nonrecursive_former_install;;
open Source_raw_ctor_value;;
open Source_recorded_crest_tail;;
open Source_recorded_ctor_assignment;;
open Source_recorded_former_context;;
open Source_recorded_lfp_data;;
open Source_recursive_contextual_ctor;;
open Source_recursive_raw_ctor;;
open Source_resolution_fields;;

let SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RAW_CONSTRUCTOR = prove
 (`!S cval env mode anyFuel p isRec out cvs p1 ctx hs first iws allouts phi values cv cvTa nf j ks closed
     c m cs st os st' checked s prop large fs rest vars tail.
   SetTheory S /\ GradedEnvModel S env cval /\ source_storedResolved env env /\
   (!psi. source_callsSound S cval env psi(source_pureKnot mode anyFuel)) /\
   source_callsSound S(source_recordedFormerReadings S cval env ctx iws p1 allouts cvs)out phi(source_pureKnot mode anyFuel) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds(source_pureKnot mode anyFuel)env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs 0=SOME first /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\ cv_lparams cv=source_ctxLps ctx /\
   Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))=phi /\
   source_spineFit S cval env phi(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values /\
   source_checkSumCtor(source_pureKnot mode anyFuel)out out c(source_ctxLps ctx)(source_ctxNumParams ctx)
    (LENGTH(source_contextIndices ctx m))s prop large cv nf cvTa=INR checked /\
   source_findIndex c(source_ctxNames ctx)=SOME m /\
   source_nestCtors ctx(source_pureKnot mode anyFuel)out(\crest. source_nestPos(source_pureKnot mode anyFuel)out ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)os,st') /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) /\
   source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(vars,tail) /\
   source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,rest) /\
   ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)nf closed) /\
   source_lfpCore S(source_recordedLfpData S cval env ctx iws p1 allouts) ==>
   st_mem S(source_recordedCtorAt S cval env phi ctx(\i. st_empty S)values iws p1 allouts j nf closed)
    (interp S(source_recordedFormerReadings S cval env ctx iws p1 allouts cvs)out rest phi(source_consValues values(\i. st_empty S)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`c:kname`;`source_ctxLps ctx`;`source_ctxNumParams ctx`;
      `LENGTH(source_contextIndices ctx m)`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;
      `cvTa:constant_val`;`checked:constant_val#klevel list`]SOURCE_SUM_CTOR_PARAMETER_CHECKS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctorReturnChecked out c(source_ctxLps ctx)(source_ctxNumParams ctx)
    (LENGTH(source_contextIndices ctx m))cv nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUM_CTOR_RETURN_CHECKED];ALL_TAC] THEN
  SUBGOAL_THEN `GSat S(source_recordedFormerReadings S cval env ctx iws p1 allouts cvs)out
    (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_recordedCarrierFrame S cval env phi ctx(\i. st_empty S)values iws p1 allouts)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_CARRIER_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`first:constant_val`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval env ctx iws p1 allouts)=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p1 allouts)phi
    (source_consValues values(\i. st_empty S))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_LFP_PARAM_SAT] THEN MAP_EVERY EXISTS_TAC[`\i:num. st_empty S`;`values:V list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `source_recordedFormerReadings S cval env ctx iws p1 allouts cvs`;`out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `\i:num. st_empty S`;`values:V list`;`iws:(kname->num)->num->num`;`p1:source_block_shape`;
    `allouts:((source_nest_kind list#kexpr)list)list`;`source_pureKnot mode anyFuel`;`source_whnfWalkFuel`;`hs:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`c:kname`;`m:num`;`j:num`;`source_pureKnot mode anyFuel`;
    `p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`mode:source_mode`;`anyFuel:num`]SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_CONTEXTUAL_CONSTRUCTOR_VALUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];
      ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
      ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
      ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY]];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_TAIL_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;`first:constant_val`;
    `cv:constant_val`;`crest:kexpr`;`vars:kexpr list`;`tail:kexpr`;`fs:kexpr list`] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_CTOR_AT] THEN ASM_MESON_TAC[]);;
let source_anyfuel_recursive_raw_ctor_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RAW_CONSTRUCTOR",SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RAW_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_recursive_raw_ctor_theorems;;
