(* Apply the checked stored-rule contract to its exact original opening.
   Prefix and field spines stay separate until the dependency-preserving join. *)
open Con_leche;;
open Source_pass_ordinary_values;;
open Source_rule_prefix_fit;;
let SOURCE_ORDINARY_RULE_APPLICATION = prove
 (`!g c x rhs fvs res S cval env phi rho prefix fields.
   source_ordinaryRuleMembership g c x rhs /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   SetTheory S /\ source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
     (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields ==>
   st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields))
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)
      (source_ordinaryConclusion g c x fvs res))phi(source_consValues fields(source_consValues prefix rho)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORDINARY_RULE_MEMBERSHIP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `fvs':kexpr list`(X_CHOOSE_THEN `res':kexpr`
    (X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fvs':kexpr list=fvs /\ (res':kexpr)=res` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho
    (source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))(APPEND prefix fields)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_RULE_PREFIX_FIT];ALL_TAC] THEN
  ASM_MESON_TAC[]);;
let source_ordinary_rule_application_theorems=[
 "SOURCE_ORDINARY_RULE_APPLICATION",SOURCE_ORDINARY_RULE_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ORDINARY RULE APPLICATION VERIFIED] %s\n%!" name)source_ordinary_rule_application_theorems;;
