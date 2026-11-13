(* The checked constructor's raw parameter fit is transported through the
   actual accepted former telescope to the prior model's first member. *)
open Con_leche;;
open Source_ctor_parameter_fit;;
open Source_typed_field_transfer;;
let SOURCE_SUM_CTOR_PRIOR_PARAMETERS = prove
 (`!S cval env next out phi q r np ms cvTa sf t lps ni s prop large cv nf checked fs rest rho values.
   SetTheory S /\ GradedTransfer S cval env next out /\
   source_callsSound S cval env phi q /\ source_callsSound S next out phi r /\
   source_checkBlockTele q env np ms=INR(cvTa,sf) /\
   source_checkSumCtor r out out t lps np ni s prop large cv nf cvTa=INR checked /\
   source_stripPis np(cv_type cv)=SOME(fs,rest) ==>
   (source_spineFit S next out phi rho fs values <=>
    source_spineFit S cval env phi rho(source_formerParameters np cvTa)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!sigma. source_gradedTy S cval env phi sigma(cv_type cvTa)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_FORMER_TYPE];ALL_TAC] THEN
  SUBGOAL_THEN `!sigma. source_gradedTy S next out phi sigma(cv_type cvTa)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedTransfer;SOURCE_GRADEDTY];ALL_TAC] THEN
  SUBGOAL_THEN `source_stripPis np(cv_type cvTa)=SOME(source_formerParameters np cvTa,source_mkPis(source_formerIndices np cvTa)(ESort sf))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_STORED_FORMER_PARAMETERS];ALL_TAC] THEN
  SUBGOAL_THEN `source_goodFields S cval env phi rho(source_formerParameters np cvTa)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN EXISTS_TAC `source_mkPis(source_formerIndices np cvTa)(ESort sf)` THEN
    SUBGOAL_THEN `source_mkPis(source_formerParameters np cvTa)(source_mkPis(source_formerIndices np cvTa)(ESort sf))=cv_type cvTa`
      SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_STORED_FORMER_TELESCOPE];ASM_MESON_TAC[SOURCE_GRADEDTY]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;`r:source_calls`;
    `out:kenv`;`t:kname`;`lps:kname list`;`np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;
    `cv:constant_val`;`nf:num`;`cvTa:constant_val`;`checked:constant_val#klevel list`;`fs:kexpr list`;`rest:kexpr`;
    `source_formerParameters np cvTa`;`source_mkPis(source_formerIndices np cvTa)(ESort sf)`;`rho:num->V`;`values:V list`]
    SOURCE_SUM_CTOR_PARAMETER_FIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_GOOD_SPINE_TRANSFER]);;
let SOURCE_ACCEPTED_CTOR_FIRST_PARAMETERS = prove
 (`!S cval env next out phi q r p isRec cvs p1 first cvTa t lps ni s prop large cv nf checked fs rest rho values.
   SetTheory S /\ GradedTransfer S cval env next out /\
   source_callsSound S cval env phi q /\ source_callsSound S next out phi r /\
   source_checkBlockInds q env p isRec=INR(out,cvs,p1) /\ source_nthOption cvs 0=SOME first /\ MEM cvTa cvs /\
   source_checkSumCtor r out out t lps(source_bs_nP p)ni s prop large cv nf cvTa=INR checked /\
   source_stripPis(source_bs_nP p)(cv_type cv)=SOME(fs,rest) ==>
   (source_spineFit S next out phi rho fs values <=>
    source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)first)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ms sf. MEM ms(source_bs_members p) /\ source_checkBlockTele q env(source_bs_nP p)ms=INR(cvTa,sf)`
    (X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `sf:klevel` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S next out phi rho fs values <=>
    source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)cvTa)values` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SUM_CTOR_PRIOR_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`q:source_calls`;`r:source_calls`;`ms:source_member_shape`;`sf:klevel`;`t:kname`;`lps:kname list`;
      `ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`checked:constant_val#klevel list`;`rest:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_PARAMETER_FIT]);;
let source_ctor_prior_parameters_theorems=[
 "SOURCE_SUM_CTOR_PRIOR_PARAMETERS",SOURCE_SUM_CTOR_PRIOR_PARAMETERS;
 "SOURCE_ACCEPTED_CTOR_FIRST_PARAMETERS",SOURCE_ACCEPTED_CTOR_FIRST_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR PRIOR PARAMETERS VERIFIED] %s\n%!" name)source_ctor_prior_parameters_theorems;;
