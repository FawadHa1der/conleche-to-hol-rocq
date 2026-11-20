(* Actual container collection retains constructor identity and both
   arities, including its position in the stored former's constructor list. *)
open Con_leche;;
open Source_container_signature_closure;;
open Source_nest_fields;;
let SOURCE_NEST_CTOR_ENTRY_KIND = prove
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
let SOURCE_NEST_CONTAINER_CTOR_ORIGIN = prove
 (`!ctx ind former caps np cs ca.
   source_ctxFind ctx ind=SOME(CIIndAll former caps) /\
   source_nestContainer ctx ind=SOME(np,cs) /\ MEM ca cs ==>
   ?name entry. MEM name(caps_ctors caps) /\
    source_ctxFind ctx name=SOME(CICtor(FST entry)(FST(SND entry))(SND(SND entry))) /\
    source_nestCtorEntry ind(CICtor(FST entry)(FST(SND entry))(SND(SND entry)))=SOME entry /\
    ca=(FST entry,SND(SND entry))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestContainer ctx ind=SOME(np,cs)` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CONTAINER;LET_DEF;LET_END_DEF] THEN
  MP_TAC(ISPEC `source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps)`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `head:constant_val#num#num`(X_CHOOSE_THEN `tail:(constant_val#num#num)list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[MEM];ALL_TAC] THEN
  SUBGOAL_THEN `?entry. MEM entry(source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps)) /\
    ca=(FST(entry:constant_val#num#num),SND(SND entry))`
    (X_CHOOSE_THEN `entry:constant_val#num#num` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  UNDISCH_TAC `MEM(entry:constant_val#num#num)(source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps))` THEN
  REWRITE_TAC[SOURCE_FILTER_MAP_MEMBER;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ci=CICtor(FST entry)(FST(SND entry))(SND(SND entry))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTOR_ENTRY_KIND];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`name:kname`;`entry:constant_val#num#num`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_GROUP_CTOR_ORIGIN = prove
 (`!names ctx np cs ca. source_nestGroupCtors ctx np names=INR cs /\ MEM ca cs ==>
   ?name actual local. MEM name names /\ source_nestContainer ctx name=SOME(actual,local) /\ MEM ca local`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROUP_CTORS;injectivity "sum";MEM] THEN MESON_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROUP_CTORS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `MEM(ca:constant_val#num)(SND(x:num#(constant_val#num)list)) \/ MEM ca(x'':(constant_val#num)list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_APPEND];
    MAP_EVERY EXISTS_TAC[`h:kname`;`FST(x:num#(constant_val#num)list)`;`SND(x:num#(constant_val#num)list)`] THEN
    ASM_REWRITE_TAC[MEM;PAIR];
    FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`np:num`;`x'':(constant_val#num)list`;`ca:constant_val#num`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[MEM]]);;
let source_container_ctor_origins_theorems=[
 "SOURCE_NEST_CTOR_ENTRY_KIND",SOURCE_NEST_CTOR_ENTRY_KIND;
 "SOURCE_NEST_CONTAINER_CTOR_ORIGIN",SOURCE_NEST_CONTAINER_CTOR_ORIGIN;
 "SOURCE_NEST_GROUP_CTOR_ORIGIN",SOURCE_NEST_GROUP_CTOR_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER CTOR ORIGINS VERIFIED] %s\n%!" name)source_container_ctor_origins_theorems;;
