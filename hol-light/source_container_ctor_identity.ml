(* Actual stored lookups determine the complete constructor record, even
   if a constructor-name metadata list repeats an entry. *)
open Con_leche;;
open Source_class_ctor_identity;;
open Source_basis_recursors;;
let SOURCE_NEST_CTOR_ENTRY_EXACT = prove
 (`!ind ci entry. source_nestCtorEntry ind ci=SOME entry ==>
   ci=CICtor(FST entry)(FST(SND entry))(SND(SND entry))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ci:constant_info`(cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_NEST_CTOR_ENTRY;distinctness "option"] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[distinctness "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"]) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in
   if b=`entry:constant_val#num#num` then SUBST_ALL_TAC(SYM th) else failwith "entry output") THEN
  REWRITE_TAC[FST;SND]);;
let SOURCE_TARGET_CONTAINER_RECORDED = prove
 (`!env ind np cs ca. source_targetCtorsOf env ind=SOME(np,cs) /\ MEM ca cs ==>
   ?n. Env_find env(cv_name(FST ca))=SOME(CICtor(FST ca)n(SND ca))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[distinctness "option";LET_DEF;LET_END_DEF]) THEN
  (fun ((asl,w)as goal)->
   let tm=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_filterMap" with Failure _->false)w in
   (MP_TAC(ISPEC tm(cases "list")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)))goal) THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ;MEM;MEM_MAP] THENL
   [MESON_TAC[MEM];ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?entry. MEM entry(source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(caps_ctors a1)) /\
     ca=(FST(entry:constant_val#num#num),SND(SND entry))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  UNDISCH_TAC `MEM(entry:constant_val#num#num)(source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(caps_ctors a1))` THEN
  REWRITE_TAC[SOURCE_FILTER_MAP_MEMBER;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ci=CICtor(FST(entry:constant_val#num#num))(FST(SND entry))(SND(SND entry))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTOR_ENTRY_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `cv_name(FST(entry:constant_val#num#num))=name` ASSUME_TAC THENL
   [MP_TAC(SPECL[`env:kenv`;`name:kname`;`CICtor(FST(entry:constant_val#num#num))(FST(SND entry))(SND(SND entry))`]SOURCE_LOOKUP_NAME) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  EXISTS_TAC `FST(SND(entry:constant_val#num#num))` THEN ASM_REWRITE_TAC[FST;SND]);;
let SOURCE_TARGET_CONTAINER_KEY_FUNCTIONAL = prove
 (`!env ind np cs. source_targetCtorsOf env ind=SOME(np,cs) ==>
   source_keyFunctional(\ca. cv_name(FST ca))cs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_KEY_FUNCTIONAL] THEN
  MAP_EVERY X_GEN_TAC[`a:constant_val#num`;`b:constant_val#num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?na. Env_find env(cv_name(FST a))=SOME(CICtor(FST a)na(SND a))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_CONTAINER_RECORDED];ALL_TAC] THEN
  SUBGOAL_THEN `?nb. Env_find env(cv_name(FST b))=SOME(CICtor(FST b)nb(SND b))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_CONTAINER_RECORDED];ALL_TAC] THEN
  SUBGOAL_THEN `FST(a:constant_val#num)=FST b /\ SND a=SND b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];
    ASM_MESON_TAC[ISPEC `a:constant_val#num` PAIR;ISPEC `b:constant_val#num` PAIR]]);;
let source_container_ctor_identity_theorems=[
 "SOURCE_NEST_CTOR_ENTRY_EXACT",SOURCE_NEST_CTOR_ENTRY_EXACT;
 "SOURCE_TARGET_CONTAINER_RECORDED",SOURCE_TARGET_CONTAINER_RECORDED;
 "SOURCE_TARGET_CONTAINER_KEY_FUNCTIONAL",SOURCE_TARGET_CONTAINER_KEY_FUNCTIONAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONTAINER CTOR IDENTITY VERIFIED] %s\n%!" name)source_container_ctor_identity_theorems;;
