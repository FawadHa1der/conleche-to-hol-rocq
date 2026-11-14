(* Checked ordinary rule rows consume the actual successful rule loop;
   the generated RHS equation is derived rather than supplied. *)
open Con_leche;;
open Source_checked_rule_origins;;
open Source_ready_branch_values;;
let SOURCE_CHECKED_ORDINARY_RULE_MEMBER = prove
 (`!r envT envR g recOf cv c rhss j x rhs. source_generationReady g /\
   ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
   source_classRulesOk r envT envR g recOf cv c(source_getDefault(source_genCtors g)c [])=INR rhss /\
   source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\ source_nthOption rhss j=SOME rhs /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==>
   ?fvs res ws.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    (!S cval env phi rho prefix fields. SetTheory S /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
     source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
      (APPEND prefix fields) ==>
     st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields))
      (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)(source_ordinaryConclusion g c x fvs res))
       phi(source_consValues fields(source_consValues prefix rho))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM x(source_getDefault(source_genCtors g)c [])` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`source_getDefault(source_genCtors g)c []`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`cv:constant_val`;`c:num`;`rhss:kexpr list`;`j:num`;
    `x:source_class_ctor`;`rhs:kexpr`]SOURCE_CHECKED_RULES_AT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`MAP LParam(cv_lparams cv)`;`c:num`;
    `x:source_class_ctor`;`rhs:kexpr`]SOURCE_READY_ORDINARY_RULE_MEMBER) THEN ASM_REWRITE_TAC[]);;
let source_checked_ordinary_values_theorems=["SOURCE_CHECKED_ORDINARY_RULE_MEMBER",SOURCE_CHECKED_ORDINARY_RULE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE CHECKED ORDINARY VALUES VERIFIED] %s\n%!" name)source_checked_ordinary_values_theorems;;
