(* The source container lookup collects real stored constructors, so their
   declaration closure follows from the existing stored-signature invariant. *)
open Con_leche;;
open Source_target_major;;
open Source_class_signature_closure;;
let SOURCE_NEST_CTOR_ENTRY_VALUE = prove
 (`!ind ci entry. source_nestCtorEntry ind ci=SOME entry ==> toConstantVal ci=FST entry`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ci:constant_info`(cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_NEST_CTOR_ENTRY;distinctness "option"] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[distinctness "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"]) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in
   if b=`entry:constant_val#num#num` then SUBST_ALL_TAC(SYM th) else failwith "entry output") THEN
  REWRITE_TAC[toConstantVal;FST]);;
let SOURCE_TARGET_CONTAINER_ENTRIES = prove
 (`!env ind np cs ca. source_targetCtorsOf env ind=SOME(np,cs) /\ MEM ca cs ==>
   ?name ci entry. Env_find env name=SOME ci /\ source_nestCtorEntry ind ci=SOME entry /\ FST ca=FST entry`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[distinctness "option";LET_DEF;LET_END_DEF]) THEN
  (fun ((asl,w)as goal)->
   let tm=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_filterMap" with Failure _->false)w in
   (MP_TAC(ISPEC tm(cases "list")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)))goal) THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ;MEM;MEM_MAP] THENL
   [MESON_TAC[MEM];ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?entry. MEM entry(source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(caps_ctors a1)) /\
     FST(ca:constant_val#num)=FST(entry:constant_val#num#num)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FST;MEM_MAP];ALL_TAC] THEN
  UNDISCH_TAC `MEM(entry:constant_val#num#num)(source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(caps_ctors a1))` THEN
  REWRITE_TAC[SOURCE_FILTER_MAP_MEMBER;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`name:kname`;`ci:constant_info`;`entry:constant_val#num#num`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_TARGET_CONTAINER_TYPES_CLOSED = prove
 (`!env ind np cs. source_envScoped env /\ source_targetCtorsOf env ind=SOME(np,cs) ==>
   ALL(\ca. source_bvarBound(cv_type(FST ca))=0)cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `ca:constant_val#num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`ind:kname`;`np:num`;`cs:(constant_val#num)list`;`ca:constant_val#num`]SOURCE_TARGET_CONTAINER_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `ci:constant_info`
    (X_CHOOSE_THEN `entry:constant_val#num#num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FST(ca:constant_val#num)=toConstantVal ci` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTOR_ENTRY_VALUE];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS]);;
let source_container_signature_closure_theorems=[
 "SOURCE_NEST_CTOR_ENTRY_VALUE",SOURCE_NEST_CTOR_ENTRY_VALUE;
 "SOURCE_TARGET_CONTAINER_ENTRIES",SOURCE_TARGET_CONTAINER_ENTRIES;
 "SOURCE_TARGET_CONTAINER_TYPES_CLOSED",SOURCE_TARGET_CONTAINER_TYPES_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONTAINER SIGNATURE CLOSURE VERIFIED] %s\n%!" name)source_container_signature_closure_theorems;;
