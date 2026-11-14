(* Retain the actual successful hole lookup and arity guard from the
   non-product branch of source_nestPos. No abstract positivity derivation
   is substituted for the executed checker. *)
open Con_leche;;
open Source_nest_walk;;
open Source_recursive_occurrence_slots;;
let SOURCE_NEST_POS_HOLE_RUN = prove
 (`!fuel r env ctx prog dep kb e st q w i ty.
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   getAppFn w=EFVar i ty /\
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   FST(SND q)=w /\ SND(SND q)=st /\ ?h.
    source_nestHoleAt ctx prog i=SOME h /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs w) /\
    LENGTH(getAppArgs w)+LENGTH(source_keyArgs(source_holeKey h))=
      source_nestArity ctx(source_keyName(source_holeKey h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[getAppFn;injectivity "kexpr";distinctness "kexpr"]) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  TRY(FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q` THEN
  REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INR] THEN
  ASM_REWRITE_TAC[getAppFn;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    injectivity "sum";PAIR_EQ;FST;SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:source_nest_hole`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FST;SND]);;
let SOURCE_NEST_POS_HOLE_COORDINATE = prove
 (`!fuel r env ctx prog dep kb e st q w i ty.
   source_hiAt ctx(LENGTH prog)<=dep /\
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   getAppFn w=EFVar i ty /\
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   FST(SND q)=w /\ i<dep /\
   source_closedOccurrence ctx prog dep(dep-1-i)(LENGTH(getAppArgs w)) /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;`dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;
    `q:source_nest_kind#(kexpr#source_nest_state)`;`w:kexpr`;`i:num`;`ty:kexpr`]
    SOURCE_NEST_POS_HOLE_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `i<dep` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE;LTE_TRANS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_OCCURRENCE_GUARD THEN
  EXISTS_TAC `h:source_nest_hole` THEN ASM_REWRITE_TAC[]);;
let source_recursive_hole_run_theorems = [
 "SOURCE_NEST_POS_HOLE_RUN",SOURCE_NEST_POS_HOLE_RUN;
 "SOURCE_NEST_POS_HOLE_COORDINATE",SOURCE_NEST_POS_HOLE_COORDINATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE HOLE RUN VERIFIED] %s\n%!" name)source_recursive_hole_run_theorems;;
