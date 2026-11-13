(* The source constructor parameter comparison equates its own raw domain
   telescope with the accepted former's domains in the checking model. *)
open Con_leche;;
open Source_ctor_return_guards;;
open Source_parameter_agreement;;
open Source_declaration_semantics;;
let SOURCE_SUM_CTOR_PARAMETER_CHECKS = prove
 (`!r support env t lps np ni s prop large cv nf cvTa q.
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR q ==>
   source_checkConstantVal r env cv=INR T /\
   ?ctorvars ctorbody formervars formerbody.
    source_openPisAtFvars np(cv_type cv)0=SOME(ctorvars,ctorbody) /\
    source_openPisAtFvars np(cv_type cvTa)0=SOME(formervars,formerbody) /\
    source_checkDomsAt r env SourceUnsupported 0 ctorvars(MAP source_fvarTypeD formervars)np=INR T`,
  REWRITE_TAC[SOURCE_CHECK_SUM_CTOR;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THENL [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];
  MAP_EVERY EXISTS_TAC[`FST(x''' :kexpr list#kexpr)`;`SND(x''' :kexpr list#kexpr)`;
    `FST(x'''' :kexpr list#kexpr)`;`SND(x'''' :kexpr list#kexpr)`] THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[SOURCE_CHECK_DOMS_UNIT]]);;
let SOURCE_SUM_CTOR_PARAMETER_FIT = prove
 (`!S cval env phi r support t lps np ni s prop large cv nf cvTa q cfs ctail ffs ftail rho values.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR q /\
   source_fvarRange(cv_type cvTa)=0 /\ source_bvarBound(cv_type cvTa)=0 /\
   (!sigma. source_gradedTy S cval env phi sigma(cv_type cvTa)) /\
   source_stripPis np(cv_type cv)=SOME(cfs,ctail) /\ source_stripPis np(cv_type cvTa)=SOME(ffs,ftail) ==>
   (source_spineFit S cval env phi rho cfs values <=> source_spineFit S cval env phi rho ffs values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`support:kenv`;`env:kenv`;`t:kname`;`lps:kname list`;`np:num`;`ni:num`;`s:klevel`;
    `prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;`q:constant_val#klevel list`]
      SOURCE_SUM_CTOR_PARAMETER_CHECKS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ctorvars:kexpr list`(X_CHOOSE_THEN `ctorbody:kexpr`
    (X_CHOOSE_THEN `formervars:kexpr list`(X_CHOOSE_THEN `formerbody:kexpr` STRIP_ASSUME_TAC))))) THEN
  MATCH_MP_TAC SOURCE_CLOSED_PARAMETER_AGREEMENT THEN
  MAP_EVERY EXISTS_TAC[`np:num`;`r:source_calls`;`SourceUnsupported`;`cv_type cvTa`;`cv_type cv`;
    `formervars:kexpr list`;`formerbody:kexpr`;`ctorvars:kexpr list`;`ctorbody:kexpr`;`ftail:kexpr`;`ctail:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_DECLARATION_TYPE;SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CLOSED_WITH_PARAMS]);;
let source_ctor_parameter_fit_theorems=[
 "SOURCE_SUM_CTOR_PARAMETER_CHECKS",SOURCE_SUM_CTOR_PARAMETER_CHECKS;
 "SOURCE_SUM_CTOR_PARAMETER_FIT",SOURCE_SUM_CTOR_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR PARAMETER FIT VERIFIED] %s\n%!" name)source_ctor_parameter_fit_theorems;;
