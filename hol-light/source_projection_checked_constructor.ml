(* Actual accepted constructor checking supplies both the literal telescope
   grading and the annotated opened field frame. The carrier's raw witness
   is therefore sufficient for the projection typing and erased-field paths. *)
open Con_leche;;
open Source_syntax;;
open Source_context;;
open Source_block_telescope;;
open Source_block_shape;;
open Source_hole_telescope;;
open Source_hole_spines;;
open Source_former_parameters;;
open Source_parameter_context;;
open Source_open_fields;;
open Source_reopened_fields;;
open Source_type_context;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
open Source_constants;;
open Source_ctor_parameter_fit;;
open Source_sum_ctor_field_checks;;
open Source_sum_ctor_parameter_frame;;
open Source_ctor_parameter_parts;;
open Source_rule_prefix_fit;;
let SOURCE_PROJECTION_RAW_FIELD_SELECTION = prove
 (`!fs:kexpr list. !body k. k<LENGTH fs ==>
   ?ds tail. source_stripPis k(source_mkPis fs body)=SOME(ds,EForall(EL k fs)tail)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LT_0;SOURCE_STRIP_PIS;SOURCE_MK_PIS;EL;HD] THEN
    MAP_EVERY EXISTS_TAC[`[]:kexpr list`;`source_mkPis t body`] THEN REWRITE_TAC[];
    REWRITE_TAC[LENGTH;LT_SUC] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`body:kexpr`;`k:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `tail:kexpr` ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`CONS(h:kexpr)ds`;`tail:kexpr`] THEN
    ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;EL;TL]]);;
let SOURCE_PROJECTION_OPENED_RAW_FIELDS = prove
 (`!S cval env phi rho np nf cty vars tail ps fs result fvs body.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_openPisAtFvars np cty 0=SOME(vars,tail) /\
   source_stripPis np cty=SOME(ps,source_mkPis fs result) /\ LENGTH(fs:kexpr list)=nf /\
   source_framedTypeAt S cval env phi rho np tail /\
   source_openPisAtFvars nf tail np=SOME(fvs,body) ==>
   source_readFields np(MAP source_fvarTypeD fvs)=fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt np tail=source_mkPis fs result` ASSUME_TAC THENL
   [MP_TAC(SPECL[`np:num`;`cty:kexpr`;`vars:kexpr list`;`tail:kexpr`;`ps:kexpr list`;
      `source_mkPis fs result`]SOURCE_PARAMETER_CONTEXT) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt np tail=
    source_mkPis(source_readFields np(MAP source_fvarTypeD fvs))(source_readAt(np+nf)body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_FIELDS_READING THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_readFields np(MAP source_fvarTypeD fvs))=LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields np(MAP source_fvarTypeD fvs)`;`fs:kexpr list`;
    `source_readAt(np+nf)body`;`result:kexpr`]SOURCE_MK_PIS_INJECTIVE_LENGTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];MESON_TAC[]]);;
let SOURCE_SUM_CTOR_PROJECTION_INPUTS = prove
 (`!S cval env phi r support t lps np ni s prop large cv nf cvTa checked
    vars tail ps fs result fvs body rho values xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked /\
   cv_type cv=source_mkPis(APPEND ps fs)result /\ LENGTH(ps:kexpr list)=np /\ LENGTH(fs:kexpr list)=nf /\
   source_openPisAtFvars np(cv_type cv)0=SOME(vars,tail) /\
   source_openPisAtFvars nf tail np=SOME(fvs,body) /\ LENGTH(values:V list)=np /\
   source_spineFit S cval env phi rho(APPEND ps fs)(APPEND values xs) ==>
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_gradedTy S cval env phi rho(cv_type cv) /\
   source_framedTypeAt S cval env phi(source_consValues values rho)np tail /\
   source_spineFit S cval env phi(source_consValues values rho)
     (source_readFields np(MAP source_fvarTypeD fvs))xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r env cv=INR T` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUM_CTOR_PARAMETER_CHECKS];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DECLARATION_TYPE THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_stripPis np(cv_type cv)=SOME(ps,source_mkPis fs result)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(ps:kexpr list)=np`);
      ASSUME `cv_type cv=source_mkPis(APPEND ps fs)result`;SOURCE_MK_PIS_APPEND;SOURCE_STRIP_MK_PIS];ALL_TAC] THEN
  SUBGOAL_THEN `source_formerParameters np cv=ps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_PARAMETER_FIELDS THEN EXISTS_TAC `source_mkPis fs result` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho ps values /\
    source_spineFit S cval env phi(source_consValues values rho)fs xs` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`ps:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `rho:num->V`;`fs:kexpr list`;`values:V list`;`xs:V list`]SOURCE_SPINE_FIT_APPEND) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(source_consValues values rho)np tail` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
      `support:kenv`;`t:kname`;`lps:kname list`;`np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;
      `cv:constant_val`;`nf:num`;`cvTa:constant_val`;`checked:constant_val#klevel list`;`vars:kexpr list`;`tail:kexpr`;
      `rho:num->V`;`values:V list`]SOURCE_SUM_CTOR_PARAMETER_FRAME) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readFields np(MAP source_fvarTypeD fvs)=fs` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_OPENED_RAW_FIELDS THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `source_consValues(values:V list)(rho:num->V)`;`nf:num`;`cv_type cv`;`vars:kexpr list`;`tail:kexpr`;
      `ps:kexpr list`;`result:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]);;
let source_projection_checked_constructor_theorems=[
 "SOURCE_PROJECTION_RAW_FIELD_SELECTION",SOURCE_PROJECTION_RAW_FIELD_SELECTION;
 "SOURCE_PROJECTION_OPENED_RAW_FIELDS",SOURCE_PROJECTION_OPENED_RAW_FIELDS;
 "SOURCE_SUM_CTOR_PROJECTION_INPUTS",SOURCE_SUM_CTOR_PROJECTION_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION CHECKED CONSTRUCTOR VERIFIED] %s\n%!" name)source_projection_checked_constructor_theorems;;
