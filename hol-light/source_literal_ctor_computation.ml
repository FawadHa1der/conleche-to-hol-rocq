(* Original raw constructor fits determine the installed constructor's
   concrete injection, including proposition erasure. *)
open Con_leche;;
open Source_stored_literal_field_fit;;
open Source_stored_ctor_value_application;;
let SOURCE_LFP_LITERAL_CTOR_VALUE = prove
 (`!S D m j cv nf us cval env phi ps rawfs body values xs fs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   cv_type cv=source_mkPis(APPEND ps rawfs)body /\ LENGTH ps=LENGTH(source_lfpParams D) /\ LENGTH rawfs=nf /\
   LENGTH values=LENGTH ps /\
   source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)(\i. st_empty S)(APPEND ps rawfs)(APPEND values xs) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_lfpCtorValues S D cval env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) ==>
   !rho. spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)(APPEND values xs)=
    source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `rho:num->V` THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_LFP_LITERAL_CTOR_FITS)))SOURCE_LFP_LITERAL_CTOR_FITS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAM_LAW];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`m:num`;`j:num`;
    `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`;`phi:kname->num`;`us:klevel list`;`rho:num->V`;
    `values:V list`;`xs:V list`;`fs:kexpr list`]SOURCE_LFP_CTOR_VALUE_APPLICATION) THEN ASM_REWRITE_TAC[]);;
let source_literal_ctor_computation_theorems=["SOURCE_LFP_LITERAL_CTOR_VALUE",SOURCE_LFP_LITERAL_CTOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LITERAL CTOR COMPUTATION VERIFIED] %s\n%!" name)source_literal_ctor_computation_theorems;;
