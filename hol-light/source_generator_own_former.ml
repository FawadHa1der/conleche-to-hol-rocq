(* Own-member generation retains the exact accepted raw former. The
   source own-member guard also fixes its original universe vector. *)
open Con_leche;;
open Source_generator_former_origin;;
open Source_self_levels;;
let SOURCE_GENERATOR_OWN_FORMER = prove
 (`!g env cvs c t cv.
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)=SOME t /\
   source_nthOption cvs t=SOME cv ==> source_getDefault(source_genFormerTys g)c(EBVar 0)=cv_type cv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_getDefault(cvs:constant_val list)t(MK_constant_val NAnon [](EBVar 0))=cv` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GET_DEFAULT_NTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`env:kenv`;`cvs:constant_val list`;`c:num`]SOURCE_GENERATOR_FORMER_ORIGIN) THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_FORMER_TY;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_GENERATOR_OWN_INSTANCE = prove
 (`!g env cvs c t cv.
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)=SOME t /\
   source_nthOption cvs t=SOME cv /\
   source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)=MAP LParam(cv_lparams cv) ==>
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)
    (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INSTANTIATE_SELF] THEN
  MATCH_MP_TAC SOURCE_GENERATOR_OWN_FORMER THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cvs:constant_val list`;`t:num`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_TARGET_OWN_MAJOR_METADATA = prove
 (`!env p ctors pfvs fvs mty n us t major.
   getAppFn mty=EConst n us /\ source_findIndex n(source_memberNames p)=SOME t /\
   source_targetMajorOf env p ctors pfvs fvs mty=INR major ==>
   source_majorInd major=n /\ source_majorLevels major=MAP LParam(source_blockLps p) /\
   source_majorMember major=SOME t /\ source_majorNumParams major=source_bs_nP p /\
   source_majorArgs major=source_take(source_bs_nP p)fvs /\
   ?ms cs. source_nthOption(source_bs_members p)t=SOME ms /\ source_nthOption ctors t=SOME cs /\
     source_majorNumIndices major=source_ms_nIdx ms /\ source_majorCtors major=cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`p:source_block_shape`;`ctors:((constant_val#num)list)list`;`pfvs:kexpr list`;
   `fvs:kexpr list`;`mty:kexpr`;`n:kname`;`us:klevel list`;`t:num`;`major:source_target_major`]
   SOURCE_TARGET_MAJOR_MEMBER_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_MAJORIND;SOURCE_MAJORLEVELS;SOURCE_MAJORMEMBER;SOURCE_MAJORNUMPARAMS;SOURCE_MAJORARGS;
   SOURCE_MAJORNUMINDICES;SOURCE_MAJORCTORS] THEN ASM_MESON_TAC[]);;
let source_generator_own_former_theorems=[
 "SOURCE_GENERATOR_OWN_FORMER",SOURCE_GENERATOR_OWN_FORMER;
 "SOURCE_GENERATOR_OWN_INSTANCE",SOURCE_GENERATOR_OWN_INSTANCE;
 "SOURCE_TARGET_OWN_MAJOR_METADATA",SOURCE_TARGET_OWN_MAJOR_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATOR OWN FORMER VERIFIED] %s\n%!" name)source_generator_own_former_theorems;;
