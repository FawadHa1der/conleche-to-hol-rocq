(* Actual source inference and ensureSort establish the constructor
   crest's framed type in its concrete parameter/member-hole context. *)
open Con_leche;;
open Source_syntax;;
open Source_semantic_services;;
open Source_projection_run;;
open Source_nest_fields;;
open Source_binding_context;;
open Source_variable_context;;
open Source_bound_variables;;
open Source_crest_bindings;;
let SOURCE_CHECKED_CREST_TYPE = prove
 (`!S cval env phi r names us ds holes cty crest ty u rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCrest names us ds holes cty=SOME crest /\
   source_call_infer r env(LENGTH(APPEND ds holes))crest=INR ty /\
   source_ensureSort r env(LENGTH(APPEND ds holes))ty=INR u ==>
   source_framedTypeAt S cval env phi rho(LENGTH(APPEND ds holes))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(LENGTH(APPEND(ds:kexpr list)holes))crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
      SOURCE_CREST_FRAME) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_knownVariables(APPEND ds holes)crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`;
      `APPEND(ds:kexpr list)holes`] SOURCE_CREST_KNOWN) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_SELF];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `LENGTH(APPEND(ds:kexpr list)holes)`;`source_variableContext(APPEND ds holes)`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;`rho:num->V`]
    SOURCE_EXACT_CHECKED_TYPE) THEN ASM_SIMP_TAC[SOURCE_VARIABLE_CONTEXT_LENGTH;SOURCE_VARIABLE_EXACT_BINDINGS]);;
let SOURCE_ACCEPTED_CREST_TYPE = prove
 (`!S cval env phi r ctx rec prog hi us ds names holes cv nf cs st out crest rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR out /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
   source_framedTypeAt S cval env phi rho hi crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;
    `out:((source_nest_kind list#kexpr)list#source_nest_state)`] SOURCE_NEST_CTORS_HEAD_TYPED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `other:kexpr`
    (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `other:kexpr=crest` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;`rho:num->V`]
      SOURCE_CHECKED_CREST_TYPE) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0] THEN ASM_MESON_TAC[]);;
let source_crest_checked_theorems = [
 "SOURCE_CHECKED_CREST_TYPE",SOURCE_CHECKED_CREST_TYPE;
 "SOURCE_ACCEPTED_CREST_TYPE",SOURCE_ACCEPTED_CREST_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST CHECKED VERIFIED] %s\n%!" name)source_crest_checked_theorems;;
