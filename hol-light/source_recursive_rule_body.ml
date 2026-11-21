(* The actual recursive rule generator supplies the lambda body, selected
   minor, and filtered recursive lambdas used by its interpretation. *)
open Con_leche;;
open Source_generated_rule_calls;;
open Source_generated_arguments;;
open Source_reading_lambdas;;
let SOURCE_RECURSIVE_RULE_RUN = prove
 (`!g recOf us c x rhs. source_classGenRule g recOf us c x=SOME rhs <=>
   ?found fvs rest ws ihs.
    source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
     (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
    rhs=source_closeLams(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))0
      (mkAppN(source_slotVar g(FST found))(APPEND fvs ihs))`,
  REWRITE_TAC[SOURCE_CLASS_GEN_RULE;LET_DEF;LET_END_DEF;
    GSYM(REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_RULE_IH)] THEN
  REWRITE_TAC[SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option";ETA_AX] THEN MESON_TAC[]);;
let SOURCE_RECURSIVE_BODY_VALUE = prove
 (`!g slot n e fvs body ihs prefix fields S cval env phi rho.
   source_openPisAtFvars n e(LENGTH(source_genPrefix g))=SOME(fvs,body) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(fields:V list)=n /\
   source_genNumParams g+slot<LENGTH prefix ==>
   interp S cval env(source_readAt(LENGTH prefix+n)(mkAppN(source_slotVar g slot)(APPEND fvs ihs)))phi
    (source_consValues(APPEND prefix fields)rho)=
   spine_apps S(EL(source_genNumParams g+slot)prefix)
    (APPEND fields(MAP(\ih. interp S cval env(source_readAt(LENGTH prefix+n)ih)phi
       (source_consValues(APPEND prefix fields)rho))ihs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;MAP_APPEND] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(LENGTH prefix+n)(source_slotVar g slot))phi
    (source_consValues(APPEND prefix fields)rho)=EL(source_genNumParams g+slot)prefix` SUBST1_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`slot:num`;`prefix:V list`;`fields:V list`;`S:st_ops`;
     `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_SLOT_PREFIX_VALUE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[SOURCE_CONS_VALUES_APPEND] THEN
  MATCH_MP_TAC SOURCE_OPEN_PIS_FIELD_VALUES THEN MAP_EVERY EXISTS_TAC[`e:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECURSIVE_RULE_APPLY = prove
 (`!S cval env phi rho g recOf us c x rhs found fvs rest ws ihs prefix fields.
   SetTheory S /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   source_classGenRule g recOf us c x=SOME rhs /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))) /\
   source_fvarRange(mkAppN(source_slotVar g(FST found))(APPEND fvs ihs))<=LENGTH(source_genPrefix g)+LENGTH fvs /\
   source_bvarBound(mkAppN(source_slotVar g(FST found))(APPEND fvs ihs))=0 /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
     (APPEND prefix fields) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(fields:V list)=source_ctorNumFields x /\
   source_genNumParams g+FST found<LENGTH prefix ==>
   spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)=
   spine_apps S(EL(source_genNumParams g+FST found)prefix)
    (APPEND fields(MAP(\ih. interp S cval env(source_readAt(LENGTH prefix+source_ctorNumFields x)ih)phi
      (source_consValues(APPEND prefix fields)rho))ihs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rhs=source_closeLams(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))0
    (mkAppN(source_slotVar g(FST(found:num#source_class_slot)))(APPEND fvs ihs))` SUBST1_TAC THENL
   [SUBGOAL_THEN `source_classGenRule g recOf us c x=SOME
      (source_closeLams(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))0
        (mkAppN(source_slotVar g(FST(found:num#source_class_slot)))(APPEND fvs ihs)))` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_RECURSIVE_RULE_RUN] THEN
      MAP_EVERY EXISTS_TAC[`found:num#source_class_slot`;`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[injectivity "option"]];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)`;`0`;
    `mkAppN(source_slotVar g(FST(found:num#source_class_slot)))(APPEND fvs ihs)`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`APPEND(prefix:V list)fields`]
    SOURCE_GENERATED_LAMS_APPLY_READING) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP;ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(found:num#source_class_slot)`;`source_ctorNumFields x`;
    `source_ctorDeclared x`;`fvs:kexpr list`;`rest:kexpr`;`ihs:kexpr list`;`prefix:V list`;`fields:V list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_RECURSIVE_BODY_VALUE) THEN
  ASM_REWRITE_TAC[]);;
let source_recursive_rule_body_theorems=[
 "SOURCE_RECURSIVE_RULE_RUN",SOURCE_RECURSIVE_RULE_RUN;
 "SOURCE_RECURSIVE_BODY_VALUE",SOURCE_RECURSIVE_BODY_VALUE;
 "SOURCE_RECURSIVE_RULE_APPLY",SOURCE_RECURSIVE_RULE_APPLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE RULE BODY VERIFIED] %s\n%!" name)source_recursive_rule_body_theorems;;
