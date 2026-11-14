(* Readiness and the actual selected minor determine all result bounds;
   no annotation-frame contract is added to the source checker. *)
open Con_leche;;
open Source_ordinary_result_bounds;;
open Source_ready_rhs_values;;
open Source_ready_minor_reading;;
let SOURCE_READY_CLASS_ARGUMENT_BOUNDS = prove
 (`!g c. source_generationReady g ==>
   ALL(\a. source_fvarRange a<=LENGTH(source_genPrefix g) /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`0`]SOURCE_READY_MAJOR_RANGES) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY;SOURCE_GENERATION_CLOSED] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g` THEN ASM_MESON_TAC[SOURCE_READY_PREFIX_LOWER;ALL_MEM];
    ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_READY_FOUND_MOTIVE_BOUNDS = prove
 (`!g c x found. source_generationReady g /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found ==>
   source_fvarRange(source_motVar g c)<=LENGTH(source_genPrefix g) /\ source_bvarBound(source_motVar g c)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`]SOURCE_SELECTED_MINOR_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ihs:(num#num)list` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g+FST(found:num#source_class_slot)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_READY_MINOR_MOTIVE_RANGE THEN MAP_EVERY EXISTS_TAC[`cv_name(source_ctorVal x)`;`ihs:(num#num)list`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SOURCE_READY_SLOT_BOUND;LT_IMP_LE]];
    REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_BVARBOUND]]);;
let SOURCE_READY_OPENED_CTOR_BOUNDS = prove
 (`!g c x fvs res. source_generationReady g /\ MEM x(source_getDefault(source_genCtors g)c []) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) ==>
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   ALL(\v. source_fvarRange v<=LENGTH(source_genPrefix g)+LENGTH fvs /\ source_bvarBound v=0)fvs /\
   source_fvarRange res<=LENGTH(source_genPrefix g)+LENGTH fvs /\ source_bvarBound res=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_ctorDeclared x)<=LENGTH(source_genPrefix g) /\ source_bvarBound(source_ctorDeclared x)=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`0`]SOURCE_READY_CTOR_RANGES) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g` THEN
      ASM_MESON_TAC[SOURCE_READY_PREFIX_LOWER];
      UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY;SOURCE_GENERATION_CLOSED] THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_ERASED_FIELD_FRAMES THEN MAP_EVERY EXISTS_TAC[`source_ctorNumFields x`;`source_ctorDeclared x`;`res:kexpr`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_OPEN_PIS_VARIABLE_BOUNDS THEN MAP_EVERY EXISTS_TAC[`source_ctorDeclared x`;`res:kexpr`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_OPEN_PIS_RESULT_RANGE THEN MAP_EVERY EXISTS_TAC[`source_ctorDeclared x`;`fvs:kexpr list`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`source_ctorNumFields x`;`source_ctorDeclared x`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`res:kexpr`]SOURCE_OPEN_BVAR_CLOSED) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let SOURCE_READY_ORDINARY_CONCLUSION_BOUNDS = prove
 (`!g c x found fvs res. source_generationReady g /\ MEM x(source_getDefault(source_genCtors g)c []) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) ==>
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=LENGTH(source_genPrefix g)+LENGTH fvs /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`]SOURCE_READY_FOUND_MOTIVE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`]SOURCE_READY_CLASS_ARGUMENT_BOUNDS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`fvs:kexpr list`;`res:kexpr`]SOURCE_READY_OPENED_CTOR_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ORDINARY_CONCLUSION_RANGE THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)` THEN ASM_REWRITE_TAC[LE_ADD];
      ASM_MESON_TAC[ALL_MEM];
      REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `LENGTH(source_genPrefix g)` THEN REWRITE_TAC[LE_ADD] THEN ASM_MESON_TAC[ALL_MEM]];
    MATCH_MP_TAC SOURCE_ORDINARY_RESULT_BVAR_CLOSED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_ready_result_bounds_theorems=[
 "SOURCE_READY_CLASS_ARGUMENT_BOUNDS",SOURCE_READY_CLASS_ARGUMENT_BOUNDS;
 "SOURCE_READY_FOUND_MOTIVE_BOUNDS",SOURCE_READY_FOUND_MOTIVE_BOUNDS;
 "SOURCE_READY_OPENED_CTOR_BOUNDS",SOURCE_READY_OPENED_CTOR_BOUNDS;
 "SOURCE_READY_ORDINARY_CONCLUSION_BOUNDS",SOURCE_READY_ORDINARY_CONCLUSION_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE READY RESULT BOUNDS VERIFIED] %s\n%!" name)source_ready_result_bounds_theorems;;
