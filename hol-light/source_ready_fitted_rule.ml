(* The actual generated recursive rule's checked scope and fitted inputs
   construct application slots for its graded lambda value. *)
open Con_leche;;
open Source_ready_named_rule_values;;
open Source_generated_fitted_slots;;
let SOURCE_READY_FITTED_RULE_SLOTS = prove
 (`!S cval env phi rho g recOf us c x rhs found fvs rest ws ihs prefix fields.
   SetTheory S /\ source_generationReady g /\ source_boundVariables(source_genParams g) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   source_classGenRule g recOf us c x=SOME rhs /\
   (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) /\
   GradedDenoted S cval env(source_readAt 0 rhs)phi rho /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
     (APPEND prefix fields) /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) ==>
   spine_slots S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(found:num#source_class_slot)<LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SELECTED_MINOR_SLOT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_genParams g)=source_genNumParams g` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_READY];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RULE_FIELDS_FRAME THEN MAP_EVERY EXISTS_TAC[`c:num`;`x:source_class_ctor`;`rest:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\ih. source_fvarRange ih<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ih=0)ihs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RULE_IHS_BOUNDS THEN MAP_EVERY EXISTS_TAC[`recOf:num->kname option`;`us:klevel list`;`fvs:kexpr list`;`ws:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(found:num#source_class_slot)`;`x:source_class_ctor`;`fvs:kexpr list`;`rest:kexpr`;`ihs:kexpr list`]
    SOURCE_READY_RECURSIVE_BODY_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rhs=source_closeLams(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))0
    (mkAppN(source_slotVar g(FST(found:num#source_class_slot)))(APPEND fvs ihs))` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_classGenRule g recOf us c x=SOME
      (source_closeLams(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))0
        (mkAppN(source_slotVar g(FST(found:num#source_class_slot)))(APPEND fvs ihs)))` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_RECURSIVE_RULE_RUN] THEN
      MAP_EVERY EXISTS_TAC[`found:num#source_class_slot`;`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[injectivity "option"]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_GENERATED_LAMS_FITTED_SLOTS THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP;ADD_CLAUSES] THEN ASM_MESON_TAC[]);;
let SOURCE_READY_GENERATED_RULE_SLOTS = prove
 (`!S cval env phi rho g recOf us c x rhs fvs rest ws prefix fields.
   SetTheory S /\ source_generationReady g /\ source_boundVariables(source_genParams g) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_classGenRule g recOf us c x=SOME rhs /\
   (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) /\
   GradedDenoted S cval env(source_readAt 0 rhs)phi rho /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
     (APPEND prefix fields) /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) ==>
   spine_slots S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_classGenRule g recOf us c x=SOME rhs`) THEN
  REWRITE_TAC[SOURCE_RECURSIVE_RULE_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `found:num#source_class_slot`(X_CHOOSE_THEN `fvs0:kexpr list`
    (X_CHOOSE_THEN `rest0:kexpr`(X_CHOOSE_THEN `ws0:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(fvs0:kexpr list,rest0:kexpr)=(fvs,rest)` (fun th->MAP_EVERY SUBST_ALL_TAC(CONJUNCTS(REWRITE_RULE[PAIR_EQ]th))) THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY ASSUME_TAC(List.filter(fun th->is_eq(concl th) &&
      (aconv(rhs(concl th)) `SOME(fvs0:kexpr list,rest0:kexpr)` || aconv(rhs(concl th)) `SOME(fvs:kexpr list,rest:kexpr)`))ths)) THEN
    ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `(ws0:kexpr list)=ws` SUBST_ALL_TAC THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY ASSUME_TAC(List.filter(fun th->is_eq(concl th) &&
      (aconv(rhs(concl th)) `SOME(ws0:kexpr list)` || aconv(rhs(concl th)) `SOME(ws:kexpr list)`))ths)) THEN
    ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_READY_FITTED_RULE_SLOTS)))SOURCE_READY_FITTED_RULE_SLOTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_ready_fitted_rule_theorems=["SOURCE_READY_FITTED_RULE_SLOTS",SOURCE_READY_FITTED_RULE_SLOTS;
 "SOURCE_READY_GENERATED_RULE_SLOTS",SOURCE_READY_GENERATED_RULE_SLOTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READY FITTED RULE VERIFIED] %s\n%!" name)source_ready_fitted_rule_theorems;;
