(* A fired major-list position selects the concrete persistent datum and
   raw constructor companions without first assuming graph decoding. *)
open Con_leche;;
open Source_generated_stored_maps;;
open Source_major_ctor_source;;
open Source_nest_context;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_signature;;
open Source_container_generated_record;;
open Source_positive_major_stored_reverse;;

open Source_generated_stored_record;;
open Source_major_stored_reverse;;
open Source_stored_ctor_syntax_state;;
let SOURCE_PASS_CONTAINER_SELECTED_CTOR_RECORD = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k j cv nf np.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_nthOption(source_majorCtors major)j=SOME(cv,nf) ==>
   ?fs former caps.
    MEM D blocks /\ m<source_lfpMembers D /\
    source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD)))SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpTableShape(source_storedClassData blocks g rd k) /\
    source_lfpCtorReturnGuards(source_storedClassData blocks g rd k)env /\
    source_lfpCtorSyntax(source_storedClassData blocks g rd k)env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)
    (source_storedClassMajor g rd k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `source_storedClassMajor g rd k`;`np:num`;`source_storedClassData blocks g rd k`;`source_storedClassMember blocks g rd k`;
    `former:constant_val`;`caps:ind_caps`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_PASS_POSITIVE_MAJOR_STORED_ROW) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM(ASSUME `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`)] THEN
  ANTS_TAC THENL [REWRITE_TAC[GSYM(ASSUME `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`)] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`source_storedClassData blocks g rd k`;`env:kenv`;`source_storedClassMember blocks g rd k`;`j:num`;
    `fs:kexpr list`;`cv_name cv`;`cv:constant_val`;`LENGTH(source_lfpParams(source_storedClassData blocks g rd k))`;`nf:num`]
    SOURCE_LFP_CTOR_SYNTAX_LOOKUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`source_storedClassData blocks g rd k`;`env:kenv`;`source_storedClassMember blocks g rd k`;`j:num`;
    `fs:kexpr list`;`cv_name cv`;`cv:constant_val`;`LENGTH(source_lfpParams(source_storedClassData blocks g rd k))`;`nf:num`]
    SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`former:constant_val`;`caps:ind_caps`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARD;SOURCE_LFP_FORMER_ENTRY]);;
let source_container_selected_record_theorems=["SOURCE_PASS_CONTAINER_SELECTED_CTOR_RECORD",SOURCE_PASS_CONTAINER_SELECTED_CTOR_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER SELECTED RECORD VERIFIED] %s\n%!" name)source_container_selected_record_theorems;;
