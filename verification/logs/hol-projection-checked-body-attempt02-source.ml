(* Successful constructor checking and projection guards type the actual
   generated field body at a literal native carrier witness. No independent
   field membership, field-context, or erased-field agreement is assumed.
   Checked execution stays in its source environment; graded transfer places
   the body in the enlarged environment containing the new projection table. *)
open Con_leche;;
open Recursor_transfer;;
open Source_context;;
open Source_block_telescope;;
open Source_hole_spines;;
open Source_type_context;;
open Source_projection_reading;;
open Source_parameters;;
open Source_telescope_context;;
open Source_typed_field_transfer;;
open Source_ctor_parameter_fit;;
open Source_declaration_semantics;;
open Source_projection_checked_constructor;;
open Source_projection_injection_fields;;
open Source_projection_fitted_witness_typing;;
let projection_body_debug name : tactic = fun goal -> print_endline name; print_goal goal; ALL_TAC goal;;
let SOURCE_CHECKED_PROJECTION_LITERAL_BODY = prove
 (`!S D cval env nextval target phi r support t lps np ni s prop large cv nf cvTa checked
    vars ctorTail ps fs result fvs body values xs m major entry us bodies sorts idxs i rho.
   SetTheory S /\ source_lfpInjectionLaw S D /\ GradedTransfer S cval env nextval target /\
   source_callsSound S cval env(Level_substFn phi(source_pe_levelparams entry)us)r /\
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked /\
   cv_type cv=source_mkPis(APPEND ps fs)result /\ LENGTH(ps:kexpr list)=np /\ LENGTH(fs:kexpr list)=nf /\
   source_openPisAtFvars np(cv_type cv)0=SOME(vars,ctorTail) /\
   source_openPisAtFvars nf ctorTail np=SOME(fvs,body) /\ LENGTH(values:V list)=np /\ LENGTH(xs:V list)=nf /\
   source_spineFit S nextval target(Level_substFn phi(source_pe_levelparams entry)us)
     (\k. st_empty S)(APPEND ps fs)(APPEND values xs) /\
   source_checkStructFieldSortsI r env prop large s np fvs idxs nf=INR sorts /\
   i<nf /\ source_pe_fieldsort entry=source_getDefault(source_structProjGuards(cv_type cv)np nf sorts)i LZero /\
   source_pe_structsort entry=s /\ (prop <=> uc_equiv s LZero=SOME T) /\
   source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=
     Level_eval(Level_substFn phi(source_pe_levelparams entry)us)s /\
   source_entryFireOk entry us /\
   major=source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs /\
   source_structProjBodies t np nf(cv_type cv)=SOME bodies /\
   (!j. j<i ==> ?prior. Env_findProj target t j=SOME prior) /\
   source_pe_body entry=source_getDefault bodies i(EBVar 0) /\
   source_exprParams(source_pe_levelparams entry)(source_pe_body entry) /\
   LENGTH us=LENGTH(source_pe_levelparams entry) ==>
   GradedDenoted S nextval target(source_projectionBody entry us)phi(source_projectionBodyRho values major rho) /\
   st_IsTy S(interp S nextval target(source_projectionBody entry us)phi(source_projectionBodyRho values major rho)) /\
   st_mem S(st_field S(SUC i)major)
     (interp S nextval target(source_projectionBody entry us)phi(source_projectionBodyRho values major rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun goal ->
    let args=[`source_pe_body entry`;`S:st_ops`;`nextval:kname->(kname->num)->V`;`target:kenv`;
      `phi:kname->num`;`source_projectionBodyRho(values:V list)(major:V)(rho:num->V)`;
      `source_pe_levelparams entry`;`us:klevel list`] in
    let premise=CONJ(ASSUME `source_exprParams(source_pe_levelparams entry)(source_pe_body entry)`)
      (SYM(ASSUME `LENGTH(us:klevel list)=LENGTH(source_pe_levelparams entry)`)) in
    REWRITE_TAC[SOURCE_PROJECTION_BODY;MATCH_MP(SPECL args SOURCE_INTERP_LEVELS)premise;
      MATCH_MP(SPECL args SOURCE_GRADED_LEVELS)premise]goal) THEN
  SUBGOAL_THEN `source_gradedTy S cval env(Level_substFn phi(source_pe_levelparams entry)us)
    (\k. st_empty S)(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DECLARATION_TYPE THEN EXISTS_TAC `r:source_calls` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SUM_CTOR_PARAMETER_CHECKS];ALL_TAC] THEN
  SUBGOAL_THEN `source_goodFields S cval env(Level_substFn phi(source_pe_levelparams entry)us)
    (\k. st_empty S)(APPEND(ps:kexpr list)fs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN EXISTS_TAC `result:kexpr` THEN
    ASM_MESON_TAC[SOURCE_GRADEDTY];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(source_pe_levelparams entry)us)
    (\k. st_empty S)(APPEND ps fs)(APPEND(values:V list)xs)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`APPEND(ps:kexpr list)fs`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `nextval:kname->(kname->num)->V`;`target:kenv`;`Level_substFn phi(source_pe_levelparams entry)us`;
      `\k:num. st_empty S`;`APPEND(values:V list)xs`]SOURCE_GOOD_SPINE_TRANSFER) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `Level_substFn phi(source_pe_levelparams entry)us`;`r:source_calls`;`support:kenv`;`t:kname`;`lps:kname list`;
    `np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;
    `checked:constant_val#klevel list`;`vars:kexpr list`;`ctorTail:kexpr`;`ps:kexpr list`;`fs:kexpr list`;
    `result:kexpr`;`fvs:kexpr list`;`body:kexpr`;`\k:num. st_empty S`;`values:V list`;`xs:V list`]
    SOURCE_SUM_CTOR_PROJECTION_INPUTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `st_field S(SUC i)major=EL i(xs:V list) /\
    (!j. j<i /\ source_structUsedLater(cv_type cv)np j ==> st_field S(SUC j)major=EL j xs)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `phi:kname->num`;`r:source_calls`;`entry:proj_entry`;`us:klevel list`;`m:num`;`nf:num`;`prop:bool`;
      `large:bool`;`s:klevel`;`np:num`;`ctorTail:kexpr`;`fvs:kexpr list`;`body:kexpr`;`idxs:kexpr list`;
      `sorts:klevel list`;`source_consValues(values:V list)(\k:num. st_empty S)`;`xs:V list`;`cv_type cv`;`i:num`]
      SOURCE_LFP_PROJECTION_CHECKED_FIELDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE[GSYM(ASSUME
      `major=source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs`)]th))];ALL_TAC] THEN
  SUBGOAL_THEN `np+i<LENGTH(APPEND(ps:kexpr list)fs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND;LT_ADD_LCANCEL];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(ps:kexpr list)fs`;`result:kexpr`;`np+i`]SOURCE_PROJECTION_RAW_FIELD_SELECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `cv_type cv=source_mkPis(APPEND ps fs)result`)] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `selectedTail:kexpr` ASSUME_TAC)) THEN
  SUBGOAL_THEN `GradedDenoted S nextval target(cv_type cv)(Level_substFn phi(source_pe_levelparams entry)us)
    (\k. st_empty S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedTransfer;SOURCE_GRADEDTY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`nextval:kname->(kname->num)->V`;`target:kenv`;
    `Level_substFn phi(source_pe_levelparams entry)us`;`\k:num. st_empty S`;`rho:num->V`;`t:kname`;`np:num`;
    `nf:num`;`cv_type cv`;`bodies:kexpr list`;`i:num`;`ds:kexpr list`;`EL(np+i)(APPEND(ps:kexpr list)fs)`;
    `selectedTail:kexpr`;`APPEND(ps:kexpr list)fs`;`result:kexpr`;`values:V list`;`major:V`;`xs:V list`]
    SOURCE_STRUCT_PROJECTION_FITTED_WITNESS_TYPING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN
    ASM_MESON_TAC[SOURCE_GRADEDTY];ASM_REWRITE_TAC[]] THEN
  projection_body_debug "PROJECTION_BODY_FINAL_RESIDUAL");;
let source_projection_checked_body_theorems=[
 "SOURCE_CHECKED_PROJECTION_LITERAL_BODY",SOURCE_CHECKED_PROJECTION_LITERAL_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION CHECKED BODY VERIFIED] %s\n%!" name)source_projection_checked_body_theorems;;
