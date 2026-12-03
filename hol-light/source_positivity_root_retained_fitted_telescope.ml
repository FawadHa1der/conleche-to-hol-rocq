(* The actual root normalizer executes in the temporary former model.
   Its stored datum keeps the original prior model; exact checked crest
   support transports only the selected field reading between them. *)
open Con_leche;;
open Source_projection_run;;
open Source_former_context_transfer;;
open Source_resolution_record;;
open Source_resolution_fields;;

open Source_positivity_ctor_execution;;
open Source_recorded_domain_selection;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_stored_ctor_syntax;;
open Source_crest_checked;;
open Source_recorded_field_bounds;;
open Source_positivity_telescope_fit;;
open Source_field_reading_equality;;
open Source_type_context;;
open Source_constants;;
open Source_ctor_access;;
let SOURCE_POS_ROOT_RETAINED_FITTED_TELESCOPE = prove
 (`!S D cval env next normalEnv phi r ctx holes p outs iws params X rho m j fs cv nf cs roots fields idx.
   SetTheory S /\ source_callsSound S next normalEnv phi r /\
   GradedTransfer S cval env next normalEnv /\ source_retainedNames cval env next normalEnv /\
   (!crest. source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
     (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest ==>
     source_constsResolve env crest) /\
   D=source_recordedLfpData S cval env ctx iws p outs /\
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   (!psi. ALL2(ALL2(source_ctorDomainReading S cval env psi(source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes))
      (MAP source_ms_ctors(source_bs_members p))outs) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_posDeriv r normalEnv ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
    (source_ctxParams ctx)(source_ctxNames ctx)holes cs)roots /\ MEM(cv,nf)cs /\
   source_lfpCtorRawSyntax cv /\
   LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list) /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   rho=source_lfpFrame S D phi params X /\
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho /\
   source_lfpFit S D phi params X m idx j fields ==>
   ?crest ty u ks nds body children.
    source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
     (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest /\
    source_call_infer r normalEnv(source_hiAt ctx 0)crest=INR ty /\ source_ensureSort r normalEnv(source_hiAt ctx 0)ty=INR u /\
    source_posDeriv r normalEnv ctx(SourcePosTele[](source_hiAt ctx 0)nf 0 crest ks nds body)children /\
    (!child. MEM child children ==> MEM child roots) /\
    source_framedTypeAt S next normalEnv phi rho(source_hiAt ctx 0)crest /\
    source_spineFit S next normalEnv phi rho(source_readFields(source_hiAt ctx 0)nds)fields`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFrozenValues D=cval /\ source_lfpFrozenEnv D=env /\
    source_lfpFields D=source_recordedFields ctx p outs` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_recordedFields ctx p outs m)j=SOME(fs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho fs fields` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFit S D phi params X m idx j fields`) THEN
    REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;
     ASSUME `source_lfpFrozenValues D=cval`;ASSUME `source_lfpFrozenEnv D=env`;
     GSYM(ASSUME `rho=source_lfpFrame S D phi params X`)] THEN
    DISCH_THEN(X_CHOOSE_THEN `fitfs:kexpr list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `fitfs:kexpr list=fs` SUBST_ALL_TAC THENL
     [MESON_TAC[ASSUME `source_nthOption(source_lfpFields D m)j=SOME(fitfs:kexpr list)`;
       ASSUME `source_nthOption(source_lfpFields D m)j=SOME(fs:kexpr list)`;injectivity "option"];
      FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`ctx:source_nest_ctx`;`[]:source_nest_hole list`;
   `source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;
   `holes:kexpr list`;`cs:(constant_val#num)list`;`roots:source_pos_tree list`;`cv:constant_val`;`nf:num`]
   SOURCE_POS_SELECTED_CTOR_EXECUTION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_POS_CTOR_EXECUTION]] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS]
   (ASSUME `source_lfpCtorRawSyntax cv`))) THEN
  SUBGOAL_THEN `GSat S next normalEnv(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GSAT_GRADED_TRANSFER THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S next normalEnv phi rho(source_hiAt ctx 0)crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`;`r:source_calls`;
     `source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`holes:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv)`;
     `crest:kexpr`;`ty:kexpr`;`u:klevel`;`rho:num->V`]SOURCE_CHECKED_CREST_TYPE) THEN
    REWRITE_TAC[GSYM(ASSUME `source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes)`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
   `p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`;`fs:kexpr list`]
   SOURCE_RECORDED_DOMAIN_FIELDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cp:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr`
   (X_CHOOSE_THEN `rawCrest:kexpr`(fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th))))) THEN
  SUBGOAL_THEN `cp:constant_val#num=(cv,nf)` SUBST_ALL_TAC THENL
   [MESON_TAC[ASSUME `source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cp:constant_val#num)`;
     ASSUME `source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf)`;injectivity "option"];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST;SND]) THEN
  SUBGOAL_THEN `rawCrest:kexpr=crest` SUBST_ALL_TAC THENL
   [MESON_TAC[ASSUME `source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
      (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME rawCrest`;
     ASSUME `source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
      (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest`;injectivity "option"];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th->let vs,b=strip_exists(concl th) in if List.length vs=2 && can(dest_eq)b then
    X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `result:kexpr` ASSUME_TAC)th else failwith "raw crest opening") THEN
  SUBGOAL_THEN `source_readCtorFields(source_hiAt ctx 0)nf crest=source_readFields(source_hiAt ctx 0)(MAP source_fvarTypeD fvs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_READ_CTOR_FIELDS THEN EXISTS_TAC `result:kexpr` THEN
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN `source_fieldsEqual S cval env phi rho fs(source_readCtorFields(source_hiAt ctx 0)nf crest)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_readCtorFields(source_hiAt ctx 0)nf crest=source_readFields(source_hiAt ctx 0)(MAP source_fvarTypeD fvs)`] THEN FIRST_X_ASSUM(fun th->
     let vs,b=strip_forall(concl th) in if List.length vs=4 && is_imp b then
      MP_TAC(SPECL[`phi:kname->num`;`rho:num->V`;`fvs:kexpr list`;`result:kexpr`]th)
     else failwith "recorded raw field reading") THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`source_readCtorFields(source_hiAt ctx 0)nf crest`]SOURCE_FIELDS_EQUAL_SPINE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->
   ASSUME_TAC(MP(fst(EQ_IMP_RULE(SPEC `fields:V list` th)))
    (ASSUME `source_spineFit S cval env phi rho fs fields`)))] THEN
  SUBGOAL_THEN `source_constsResolve env crest` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th->let vs,b=strip_forall(concl th) in
     if List.length vs=1 && is_imp b && can (find_term (fun t->is_const t && fst(dest_const t)="source_constsResolve")) b
     then MP_TAC(SPEC `crest:kexpr`th) else failwith "exact crest support") THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)nf crest)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_CTOR_FIELDS_RESOLVES THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S next normalEnv phi rho(source_readCtorFields(source_hiAt ctx 0)nf crest)fields` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readCtorFields(source_hiAt ctx 0)nf crest`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `next:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`;`rho:num->V`;`fields:V list`]SOURCE_RESOLVED_SPINE_FIT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->
     ACCEPT_TAC(MP(snd(EQ_IMP_RULE th))(ASSUME
      `source_spineFit S cval env phi rho(source_readCtorFields(source_hiAt ctx 0)nf crest)fields`)))];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`[]:source_nest_hole list`;`source_hiAt ctx 0`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;
   `nds:kexpr list`;`body:kexpr`;`children:source_pos_tree list`;`rho:num->V`;`fields:V list`]SOURCE_POS_TELE_SPINE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->
   ASSUME_TAC(MP(snd(EQ_IMP_RULE th))
    (ASSUME `source_spineFit S next normalEnv phi rho(source_readCtorFields(source_hiAt ctx 0)nf crest)fields`)))] THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`u:klevel`;`ks:source_nest_kind list`;`nds:kexpr list`;
   `body:kexpr`;`children:source_pos_tree list`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_root_retained_fitted_telescope_theorems=["SOURCE_POS_ROOT_RETAINED_FITTED_TELESCOPE",SOURCE_POS_ROOT_RETAINED_FITTED_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT RETAINED FITTED TELESCOPE VERIFIED] %s\n%!" name)source_positivity_root_retained_fitted_telescope_theorems;;
