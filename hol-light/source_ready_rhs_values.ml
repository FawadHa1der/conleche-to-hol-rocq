(* Actual successful ordinary rule generation computes its selected minor.
   All source framing and slot-range facts come from accepted readiness. *)
open Con_leche;;
open Source_ready_rule_frames;;
open Source_ordinary_rhs_reading;;
let SOURCE_READY_SLOT_BOUND = prove
 (`!g s. source_generationReady g /\ s<LENGTH(source_genSlots g) ==>
   source_genNumParams g+s<LENGTH(source_genPrefix g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let SOURCE_READY_ORDINARY_RHS_VALUES = prove
 (`!g recOf us c x rhs. source_generationReady g /\ MEM x(source_getDefault(source_genCtors g)c []) /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\ source_classGenRule g recOf us c x=SOME rhs ==>
   ?found fvs body ws.
    source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
     (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,body) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    (!S cval env phi rho prefix fields. SetTheory S /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
     source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
      (APPEND prefix fields) ==>
     spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)=
      spine_apps S(EL(source_genNumParams g+FST found)prefix)fields)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`]
    SOURCE_GENERATED_RULE_OPEN_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `found:num#source_class_slot`(X_CHOOSE_THEN `fvs:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`found:num#source_class_slot`;`fvs:kexpr list`;`body:kexpr`;`ws:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(found:num#source_class_slot)<LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SELECTED_MINOR_SLOT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fields:V list)=source_ctorNumFields x` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`APPEND(prefix:V list)fields`]SOURCE_SPINE_FIT_LENGTH) THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_APPEND;LENGTH_MAP;EQ_ADD_LCANCEL];ALL_TAC] THEN
  MATCH_MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`c:num`;`x:source_class_ctor`;
    `found:num#source_class_slot`;`fvs:kexpr list`;`body:kexpr`;`ws:kexpr list`;`rhs:kexpr`;`prefix:V list`;`fields:V list`]
    SOURCE_ORDINARY_GENERATED_RHS_READING) THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RULE_FIELDS_FRAME THEN MAP_EVERY EXISTS_TAC[`c:num`;`x:source_class_ctor`;`body:kexpr`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`g:source_class_gen`;`FST(found:num#source_class_slot)`;`source_ctorNumFields x`;`source_ctorDeclared x`;
      `fvs:kexpr list`;`body:kexpr`]SOURCE_READY_RULE_BODY_BOUNDS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MP_TAC(SPECL[`g:source_class_gen`;`FST(found:num#source_class_slot)`;`source_ctorNumFields x`;`source_ctorDeclared x`;
      `fvs:kexpr list`;`body:kexpr`]SOURCE_READY_RULE_BODY_BOUNDS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_READY_SLOT_BOUND]]);;
let source_ready_rhs_values_theorems=[
 "SOURCE_READY_SLOT_BOUND",SOURCE_READY_SLOT_BOUND;
 "SOURCE_READY_ORDINARY_RHS_VALUES",SOURCE_READY_ORDINARY_RHS_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE READY RHS VALUES VERIFIED] %s\n%!" name)source_ready_rhs_values_theorems;;
