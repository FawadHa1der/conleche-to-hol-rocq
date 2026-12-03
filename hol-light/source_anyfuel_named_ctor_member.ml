(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_prefix;;
open Source_anyfuel_raw_ctor_value;;
open Source_context;;
open Source_ctor_parameter_exists;;
open Source_ctor_parameter_fit;;
open Source_ctor_prior_parameters;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
open Source_named_ctor_member;;
open Source_projected_values;;
open Source_raw_ctor_value;;
open Source_recorded_ctor_assignment;;
open Source_recorded_former_context;;

let SOURCE_ANYFUEL_ACCEPTED_NAMED_CONSTRUCTOR_MEMBER = prove
 (`!S cval env mode anyFuel p isRec out cvs p1 ctx hs first iws allouts cv cvTa nf j ks closed
     c m cs st os st' checked s prop large.
   SetTheory S /\ GradedEnvModel S env cval /\ source_storedResolved env env /\
   (!psi. source_callsSound S cval env psi(source_pureKnot mode anyFuel)) /\
   (!psi. source_callsSound S(source_recordedFormerReadings S cval env ctx iws p1 allouts cvs)out psi(source_pureKnot mode anyFuel)) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds(source_pureKnot mode anyFuel)env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs 0=SOME first /\ MEM cvTa cvs /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\ cv_lparams cv=source_ctxLps ctx /\
   source_checkSumCtor(source_pureKnot mode anyFuel)out out c(source_ctxLps ctx)(source_ctxNumParams ctx)
    (LENGTH(source_contextIndices ctx m))s prop large cv nf cvTa=INR checked /\
   source_findIndex c(source_ctxNames ctx)=SOME m /\
   source_nestCtors ctx(source_pureKnot mode anyFuel)out(\crest. source_nestPos(source_pureKnot mode anyFuel)out ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)os,st') /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) /\
   ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)nf closed) /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p1))allouts /\
   (!psi values. source_spineFit S cval env psi(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values ==>
     !m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 allouts m)j=SOME fs /\
      ~(Level_eval psi(source_ctxSort ctx)=0) ==>
      source_fieldBounds S cval env psi(source_recordedCarrierFrame S cval env psi ctx(\i. st_empty S)values iws p1 allouts)
       (Level_eval psi(source_ctxSort ctx))fs) ==>
   !phi rho. st_mem S(source_namedRecordedCtor S cval env
      (source_recordedFormerReadings S cval env ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf j closed phi)
     (interp S(source_recordedFormerReadings S cval env ctx iws p1 allouts cvs)out(cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`c:kname`;`source_ctxLps ctx`;`source_ctxNumParams ctx`;
      `LENGTH(source_contextIndices ctx m)`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;
      `cvTa:constant_val`;`checked:constant_val#klevel list`]SOURCE_SUM_CTOR_PARAMETER_CHECKS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?fs rest vars tail. source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,rest) /\
    source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(vars,tail)`
    (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `vars:kexpr list`
      (X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)))) THENL
   [MATCH_MP_TAC SOURCE_SUM_CTOR_PARAMETER_PARTS THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`c:kname`;`source_ctxLps ctx`;
      `LENGTH(source_contextIndices ctx m)`;`s:klevel`;`prop:bool`;`large:bool`;`nf:num`;
      `cvTa:constant_val`;`checked:constant_val#klevel list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env(source_recordedFormerReadings S cval env ctx iws p1 allouts cvs)out`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RECORDED_FORMERS_TRANSFER];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NAMED_RECORDED_CTOR_MEMBER THEN MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`rest:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE];
    ASM_MESON_TAC[SOURCE_DECLARATION_TYPE;SOURCE_GRADEDTY];ALL_TAC] THEN
  X_GEN_TAC `values:V list` THEN DISCH_TAC THEN
  ABBREV_TAC `psi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))` THEN
  SUBGOAL_THEN `source_spineFit S cval env psi(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `source_recordedFormerReadings S cval env ctx iws p1 allouts cvs`;`out:kenv`;`psi:kname->num`;
      `source_pureKnot mode anyFuel`;`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`;
      `first:constant_val`;`cvTa:constant_val`;`c:kname`;`source_ctxLps ctx`;`LENGTH(source_contextIndices ctx m)`;
      `s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`checked:constant_val#klevel list`;
      `fs:kexpr list`;`rest:kexpr`;`\i:num. st_empty S`;`values:V list`]SOURCE_ACCEPTED_CTOR_FIRST_PARAMETERS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `source_checkSumCtor(source_pureKnot mode anyFuel)out out c(source_ctxLps ctx)(source_ctxNumParams ctx)
         (LENGTH(source_contextIndices ctx m))s prop large cv nf cvTa=INR checked` THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,rest)` THEN ASM_REWRITE_TAC[]];
      MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `Level_substFn psi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))=psi` ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN REWRITE_TAC[SOURCE_RESTRICT_IDEMPOTENT];ALL_TAC] THEN
  SUBGOAL_THEN `Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))=psi` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_RECORDED_RAW_CONSTRUCTOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;`first:constant_val`;
    `cv:constant_val`;`cvTa:constant_val`;`ks:source_nest_kind list`;`c:kname`;`m:num`;`cs:(constant_val#num)list`;
    `st:source_nest_state`;`os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`checked:constant_val#klevel list`;
    `s:klevel`;`prop:bool`;`large:bool`;`fs:kexpr list`;`vars:kexpr list`;`tail:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_anyfuel_named_ctor_member_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_NAMED_CONSTRUCTOR_MEMBER",SOURCE_ANYFUEL_ACCEPTED_NAMED_CONSTRUCTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_named_ctor_member_theorems;;
