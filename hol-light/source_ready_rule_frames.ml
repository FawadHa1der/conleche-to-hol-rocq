(* The accepted prefix and actual constructor opening determine the entire
   lambda telescope frame consumed by the generated RHS interpretation. *)
open Con_leche;;
open Source_opened_rule_bounds;;
let SOURCE_RAW_FIELD_FRAMES_APPEND = prove
 (`!fs d gs. source_rawFieldFrames d(APPEND fs gs) <=>
   source_rawFieldFrames d fs /\ source_rawFieldFrames(d+LENGTH fs)gs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_RAW_FIELD_FRAMES;LENGTH;ADD_CLAUSES] THEN MESON_TAC[]);;
let SOURCE_READY_PREFIX_LOWER = prove
 (`!g. source_generationReady g ==> source_genNumParams g<=LENGTH(source_genPrefix g)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_ADD]);;
let SOURCE_READY_RULE_FIELDS_FRAME = prove
 (`!g c x fvs body. source_generationReady g /\ MEM x(source_getDefault(source_genCtors g)c []) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,body) ==>
   source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAP_APPEND;SOURCE_RAW_FIELD_FRAMES_APPEND;LENGTH_MAP;ADD_CLAUSES] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_GENERATION_READY];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_OPEN_PIS_ERASED_FIELD_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`source_ctorNumFields x`;`source_ctorDeclared x`;`body:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`0`]SOURCE_READY_CTOR_RANGES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_READY_PREFIX_LOWER THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY;SOURCE_GENERATION_CLOSED] THEN ASM_MESON_TAC[]]);;
let SOURCE_GENERATED_RULE_OPEN_PARTS = prove
 (`!g recOf us c x rhs. source_classGenRule g recOf us c x=SOME rhs ==>
   ?found fvs body ws.
    source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
     (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,body) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_GEN_RULE;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `found:num#source_class_slot`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:kexpr list#kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC[`found:num#source_class_slot`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`;`ws:kexpr list`] THEN
  ASM_REWRITE_TAC[PAIR]);;
let source_ready_rule_frames_theorems=[
 "SOURCE_RAW_FIELD_FRAMES_APPEND",SOURCE_RAW_FIELD_FRAMES_APPEND;
 "SOURCE_READY_PREFIX_LOWER",SOURCE_READY_PREFIX_LOWER;
 "SOURCE_READY_RULE_FIELDS_FRAME",SOURCE_READY_RULE_FIELDS_FRAME;
 "SOURCE_GENERATED_RULE_OPEN_PARTS",SOURCE_GENERATED_RULE_OPEN_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE READY RULE FRAMES VERIFIED] %s\n%!" name)source_ready_rule_frames_theorems;;
