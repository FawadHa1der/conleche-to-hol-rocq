(* Checked return heads prevent filterMap from dropping a stored constructor;
   the executed mutual traversal includes every selected local entry. *)
open Con_leche;;
open Source_container_ctor_origins;;
open Source_ctor_return_guards;;
let SOURCE_RETURN_CHECKED_CONTAINER_ENTRY = prove
 (`!support ind lps np ni cv nf. source_ctorReturnChecked support ind lps np ni cv nf ==>
   source_nestCtorEntry ind(CICtor cv np nf)=SOME(cv,(np,nf))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED;SOURCE_CTOR_RESID_OK] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `raw:kexpr list#kexpr` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `fields:kexpr list`(X_CHOOSE_THEN `result:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST;SND]) THEN ASM_REWRITE_TAC[SOURCE_NEST_CTOR_ENTRY]);;
let SOURCE_NEST_CONTAINER_CTOR_MEMBER = prove
 (`!ctx ind former caps actual cs name cv np nf.
   source_ctxFind ctx ind=SOME(CIIndAll former caps) /\
   source_nestContainer ctx ind=SOME(actual,cs) /\ MEM name(caps_ctors caps) /\
   source_ctxFind ctx name=SOME(CICtor cv np nf) /\
   source_nestCtorEntry ind(CICtor cv np nf)=SOME(cv,(np,nf)) ==>
   MEM(cv,nf)cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(cv,(np,nf))(source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FILTER_MAP_MEMBER] THEN EXISTS_TAC `name:kname` THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_BIND];ALL_TAC] THEN
  UNDISCH_TAC `source_nestContainer ctx ind=SOME(actual,cs)` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CONTAINER;LET_DEF;LET_END_DEF] THEN
  MP_TAC(ISPEC `source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps)`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `head:constant_val#num#num`(X_CHOOSE_THEN `tail:(constant_val#num#num)list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[MEM];
    SUBGOAL_THEN `cs=MAP(\x:constant_val#num#num. (FST x,SND(SND x)))(CONS head tail)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `(cv:constant_val,(np:num,nf:num))` THEN
      ASM_REWRITE_TAC[FST;SND] THEN ASM_MESON_TAC[]]]);;
let SOURCE_NEST_GROUP_CTOR_MEMBER = prove
 (`!names ctx np cs name actual local ca.
   source_nestGroupCtors ctx np names=INR cs /\ MEM name names /\
   source_nestContainer ctx name=SOME(actual,local) /\ MEM ca local ==> MEM ca cs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROUP_CTORS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cs=APPEND(SND(x:num#(constant_val#num)list))(x'':(constant_val#num)list)` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN REWRITE_TAC[MEM_APPEND] THEN
  SUBGOAL_THEN `name:kname=h \/ MEM name t` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM];
    DISJ1_TAC THEN SUBGOAL_THEN `(x:num#(constant_val#num)list)=(actual,local)` SUBST1_TAC THENL
     [ASM_MESON_TAC[injectivity "option"];ASM_REWRITE_TAC[SND]];
    DISJ2_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`np:num`;`x'':(constant_val#num)list`;
      `name:kname`;`actual:num`;`local:(constant_val#num)list`;`ca:constant_val#num`]) THEN ASM_REWRITE_TAC[]]);;
let source_container_ctor_coverage_theorems=[
 "SOURCE_RETURN_CHECKED_CONTAINER_ENTRY",SOURCE_RETURN_CHECKED_CONTAINER_ENTRY;
 "SOURCE_NEST_CONTAINER_CTOR_MEMBER",SOURCE_NEST_CONTAINER_CTOR_MEMBER;
 "SOURCE_NEST_GROUP_CTOR_MEMBER",SOURCE_NEST_GROUP_CTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER CTOR COVERAGE VERIFIED] %s\n%!" name)source_container_ctor_coverage_theorems;;
