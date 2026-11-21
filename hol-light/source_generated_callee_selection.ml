(* A generated recursive call's successful recursor lookup selects an
   actual accepted recursor class, including the source list lengths. *)
open Con_leche;;
open Source_generated_rule_calls;;
open Source_block_seed_run;;
open Source_rec_stage;;
let SOURCE_CLASS_READ_RECURSOR_COUNT = prove
 (`!np nPc recs rd. source_classRead np nPc recs=SOME rd ==>
   LENGTH(source_readClasses rd)=LENGTH recs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ;SOURCE_OPTION_BIND_SOME;LET_DEF;LET_END_DEF;injectivity "option"] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_READ_CLASSES] THEN ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH]);;
let SOURCE_PASS_GENERATED_RECURSOR_COUNT = prove
 (`!r fe p isRec q env g k stream gens.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classRecTysOk r env g k(source_bs_recs(source_passShape q))stream(source_readClasses(source_passReading q))=INR gens ==>
   LENGTH gens=LENGTH(source_readClasses(source_passReading q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_bs_recs(source_passShape q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_REC_TYS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_classRead(source_bs_nP(source_passShape q))
    (source_classNPcOf(source_passShape q)(source_flattenEnv(source_passEnv q)))
    (source_bs_recs(source_passShape q))=SOME(source_passReading q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN];ASM_MESON_TAC[SOURCE_CLASS_READ_RECURSOR_COUNT]]);;
let SOURCE_CLASS_REC_OF_MEMBER = prove
 (`!cs cvs t name. LENGTH cvs<=LENGTH cs /\ source_classRecOf cs cvs t=SOME name ==> MEM t cs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_REC_OF;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL[`list_of_seq I(LENGTH(cvs:constant_val list))`;
    `\i. source_getDefault(cs:num list)i 0=t`;`i:num`]SOURCE_FIND_SOME) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_SEQ_MEMBER;I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<LENGTH(cs:num list)` ASSUME_TAC THENL [ASM_MESON_TAC[LTE_TRANS];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_GET_DEFAULT;MEM_EL]);;
let SOURCE_GENERATED_RULE_CALLEE_MEMBER = prove
 (`!g rd gens us c x rhs l.
   LENGTH gens=LENGTH(source_readClasses rd) /\
   source_classGenRule g(source_classRecOf(source_readClasses rd)gens)us c x=SOME rhs /\
   l<LENGTH(source_ihRows x) ==>
   MEM(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))(source_readClasses rd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_ihRows x)l(0,(0,0)))(source_ihRows x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_classRecOf(source_readClasses rd)gens`;`us:klevel list`;
    `c:num`;`x:source_class_ctor`;`rhs:kexpr`]SOURCE_GENERATED_RULE_CALL_ROWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;
    `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASS_REC_OF_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`gens:constant_val list`;`name:kname`] THEN ASM_REWRITE_TAC[LE_REFL]);;
let source_generated_callee_selection_theorems=[
 "SOURCE_CLASS_READ_RECURSOR_COUNT",SOURCE_CLASS_READ_RECURSOR_COUNT;
 "SOURCE_PASS_GENERATED_RECURSOR_COUNT",SOURCE_PASS_GENERATED_RECURSOR_COUNT;
 "SOURCE_CLASS_REC_OF_MEMBER",SOURCE_CLASS_REC_OF_MEMBER;
 "SOURCE_GENERATED_RULE_CALLEE_MEMBER",SOURCE_GENERATED_RULE_CALLEE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALLEE SELECTION VERIFIED] %s\n%!" name)source_generated_callee_selection_theorems;;
