(* Ordinary constructor fields generate no recursive hypotheses. These
   equations expose the exact source minor type and rule body for semantic reading. *)
open Con_leche;;
let SOURCE_FILTER_MAP_NONE = prove
 (`!xs:A list. !f:A->B option. (!x. MEM x xs ==> f x=NONE) ==> source_filterMap f xs=[]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_FILTER_MAP] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;
let SOURCE_OPTION_FILTER_MAP_NONE = prove
 (`!xs:A list. !f:A->(B option)option. (!x. MEM x xs ==> f x=SOME NONE) ==> source_optionFilterMapM f xs=SOME []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_OPTION_FILTER_MAP_M] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_OPTION_BIND]);;
let SOURCE_ORDINARY_FIELD_AT = prove
 (`!ks i. ALL(\k. k=SourceFieldOrdinary)ks ==> source_getDefault ks i SourceFieldOrdinary=SourceFieldOrdinary`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_EL]);;
let SOURCE_CLASS_ORDINARY_RECS_EMPTY = prove
 (`!x. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==>
   source_filterMap(\i. match source_getDefault(source_ctorKinds x)i SourceFieldOrdinary with
    SourceFieldRecursive t tele -> SOME(i,(t,tele)) | SourceFieldOrdinary -> NONE)
    (list_of_seq(\i. i)(source_ctorNumFields x))=[]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FILTER_MAP_NONE THEN
  ASM_SIMP_TAC[SOURCE_ORDINARY_FIELD_AT]);;
let SOURCE_CLASS_ORDINARY_MINOR = prove
 (`!g c x d fvs res ws. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws ==>
   source_minorTy g c x d=SOME(source_closeTelescope(MAP source_fvarTypeD fvs)d
    (mkAppN(source_motVar g c)
     (APPEND(source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs res))
      [mkAppN(EConst(cv_name(source_ctorVal x))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
       (APPEND(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))fvs)])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_MINOR_TY;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND;FST;SND;SOURCE_CLASS_ORDINARY_RECS_EMPTY;
    LENGTH;list_of_seq;SOURCE_OPTION_MAP_M;APPEND_NIL]);;
let SOURCE_CLASS_ORDINARY_RULE = prove
 (`!g recOf rlvls c x found fvs res ws. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws ==>
   source_classGenRule g recOf rlvls c x=SOME(source_closeLams(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))0
    (mkAppN(source_slotVar g(FST found))fvs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLASS_GEN_RULE;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND;FST;SND;SOURCE_ORDINARY_FIELD_AT] THEN
  SUBGOAL_THEN `source_optionFilterMapM(\i:num. SOME(NONE:kexpr option))(list_of_seq(\i. i)(source_ctorNumFields x))=SOME []`
    ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_OPTION_FILTER_MAP_NONE THEN REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_BIND;APPEND_NIL]);;
let source_ordinary_generation_theorems=[
 "SOURCE_FILTER_MAP_NONE",SOURCE_FILTER_MAP_NONE;
 "SOURCE_OPTION_FILTER_MAP_NONE",SOURCE_OPTION_FILTER_MAP_NONE;
 "SOURCE_ORDINARY_FIELD_AT",SOURCE_ORDINARY_FIELD_AT;
 "SOURCE_CLASS_ORDINARY_RECS_EMPTY",SOURCE_CLASS_ORDINARY_RECS_EMPTY;
 "SOURCE_CLASS_ORDINARY_MINOR",SOURCE_CLASS_ORDINARY_MINOR;
 "SOURCE_CLASS_ORDINARY_RULE",SOURCE_CLASS_ORDINARY_RULE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY GENERATION VERIFIED] %s\n%!" name)source_ordinary_generation_theorems;;
