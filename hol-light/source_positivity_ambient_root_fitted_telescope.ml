(* Exact declared-root field fit reaches the actual ambient normalizer
   through the stored canonical constructor law. Tuple packing and the
   candidate family stay at the declared root valuation throughout. *)
open Con_leche;;
open Source_projection_run;;
open Source_positivity_ctor_execution;;
open Source_stored_level_fields;;
open Source_stored_canonical_telescope;;
open Source_stored_canonical_domains;;
open Source_stored_lfp_data;;
open Source_stored_ctor_syntax;;
open Source_crest_checked;;
open Source_positivity_telescope_fit;;
open Source_type_context;;
open Source_constants;;
open Source_ctor_access;;
open Source_level_support;;
open Source_parameters;;
let source_ambient_root_fit_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_POS_AMBIENT_ROOT_FITTED_TELESCOPE = prove
 (`!S D cval env phi rootPhi r ctx holes params X rho m j fs cv nf cs roots fields idx.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   source_lfpNames D=source_ctxNames ctx /\ source_lfpLparams D=source_ctxLps ctx /\
   LENGTH(source_lfpParams D)=LENGTH(source_ctxParams ctx) /\
   rootPhi=Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D)) /\
   source_lfpParamSat S D rootPhi params /\
   c_inTupleSpace(st_core S)(source_lfpLevel D rootPhi)(source_lfpWidth D)(source_lfpIndexSpace S D rootPhi params)X /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_posDeriv r env ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
    (source_ctxParams ctx)(source_ctxNames ctx)holes cs)roots /\ MEM(cv,nf)cs /\
   LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list) /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   rho=source_lfpFrame S D rootPhi params X /\
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho /\
   source_lfpFit S D rootPhi params X m idx j fields ==>
   ?crest ty u ks nds body children.
    source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
     (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest /\
    source_call_infer r env(source_hiAt ctx 0)crest=INR ty /\ source_ensureSort r env(source_hiAt ctx 0)ty=INR u /\
    source_posDeriv r env ctx(SourcePosTele[](source_hiAt ctx 0)nf 0 crest ks nds body)children /\
    (!child. MEM child children ==> MEM child roots) /\
    source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)crest /\
    source_spineFit S cval env phi rho(source_readFields(source_hiAt ctx 0)nds)fields`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`[]:source_nest_hole list`;
   `source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;
   `holes:kexpr list`;`cs:(constant_val#num)list`;`roots:source_pos_tree list`;`cv:constant_val`;`nf:num`]
   SOURCE_POS_SELECTED_CTOR_EXECUTION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_POS_CTOR_EXECUTION]] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS]
   (ASSUME `source_lfpCtorRawSyntax cv`))) THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
     `source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`holes:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv)`;
     `crest:kexpr`;`ty:kexpr`;`u:klevel`;`rho:num->V`]SOURCE_CHECKED_CREST_TYPE) THEN
    REWRITE_TAC[GSYM(ASSUME `source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes)`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
   SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `canon:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)))] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)rootPhi rho fs fields` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFit S D rootPhi params X m idx j fields`) THEN
    REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;
     GSYM(ASSUME `rho=source_lfpFrame S D rootPhi params X`)] THEN
    DISCH_THEN(X_CHOOSE_THEN `fitfs:kexpr list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `fitfs:kexpr list=fs` SUBST_ALL_TAC THENL
     [MESON_TAC[ASSUME `source_nthOption(source_lfpFields D m)j=SOME(fitfs:kexpr list)`;
       ASSUME `source_nthOption(source_lfpFields D m)j=SOME(fs:kexpr list)`;injectivity "option"];
      FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(source_ambient_root_fit_spec SOURCE_LFP_CTOR_LEVEL_CANON
   ["us",`MAP LParam(source_lfpLparams D)`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[LENGTH_MAP];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(K ALL_TAC))] THEN
  SUBGOAL_THEN `source_instantiateLevels(source_lfpLparams D)(MAP LParam(source_lfpLparams D))canon=canon` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY;LENGTH_MAP;SOURCE_EXPR_IDENTITY];ALL_TAC] THEN
  MP_TAC(source_ambient_root_fit_spec SOURCE_LFP_CTOR_LEVEL_FIELDS
   ["us",`MAP LParam(source_lfpLparams D)`;"body",`tail:kexpr`;"xs",`fields:V list`]) THEN
  REWRITE_TAC[GSYM(ASSUME `rootPhi=Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D))`);
   GSYM(ASSUME `rho=source_lfpFrame S D rootPhi params X`);
   ASSUME `source_instantiateLevels(source_lfpLparams D)(MAP LParam(source_lfpLparams D))canon=canon`] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[LENGTH_MAP];
   DISCH_THEN(fun th->ASSUME_TAC(MP(snd(EQ_IMP_RULE th))
    (ASSUME `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)rootPhi rho fs fields`)))] THEN
  SUBGOAL_THEN `source_hiAt ctx 0=LENGTH(source_lfpParams D)+source_lfpMembers D` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes)`;LENGTH_APPEND;
     ASSUME `LENGTH(source_lfpParams D)=LENGTH(source_ctxParams ctx)`;SOURCE_LFP_MEMBERS;
     ASSUME `source_lfpNames D=source_ctxNames ctx`;ASSUME `LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list)`];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields(source_hiAt ctx 0)nf crest=source_readCtorFields(source_hiAt ctx 0)nf canon` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_CREST_CANON_FIELDS THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`holes:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv)`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ASSUME `source_lfpNames D=source_ctxNames ctx`;
     ASSUME `source_lfpLparams D=source_ctxLps ctx`;
     ASSUME `LENGTH(source_lfpParams D)=LENGTH(source_ctxParams ctx)`]th));ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho(source_readCtorFields(source_hiAt ctx 0)nf crest)fields` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_readCtorFields(source_hiAt ctx 0)nf crest=source_readCtorFields(source_hiAt ctx 0)nf canon`;
     ASSUME `source_hiAt ctx 0=LENGTH(source_lfpParams D)+source_lfpMembers D`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_ambient_root_fit_spec SOURCE_POS_TELE_SPINE
   ["prog",`[]:source_nest_hole list`;"hi",`source_hiAt ctx 0`;"ts",`children:source_pos_tree list`;"xs",`fields:V list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->
   ASSUME_TAC(MP(snd(EQ_IMP_RULE th))
    (ASSUME `source_spineFit S cval env phi rho(source_readCtorFields(source_hiAt ctx 0)nf crest)fields`)))] THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`u:klevel`;`ks:source_nest_kind list`;`nds:kexpr list`;
   `body:kexpr`;`children:source_pos_tree list`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_ambient_root_fitted_telescope_theorems=[
 "SOURCE_POS_AMBIENT_ROOT_FITTED_TELESCOPE",SOURCE_POS_AMBIENT_ROOT_FITTED_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT ROOT FITTED TELESCOPE VERIFIED] %s\n%!" name)source_positivity_ambient_root_fitted_telescope_theorems;;
