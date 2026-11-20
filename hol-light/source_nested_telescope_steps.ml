(* The nested field induction yields a local support bound at every
   retained domain. Source grading supplies the payload bounds separately. *)
open Con_leche;;
open Source_nested_bound_invariant;;
open Source_recursive_telescope_access;;
open Source_field_towers;;
let SOURCE_NESTED_TELESCOPE_STEPS = new_recursive_definition list_RECURSION
 `(!S cval env phi ctx w prog d q r. source_nestedTelescopeSteps S cval env phi ctx w prog d [] q r <=> T) /\
  (!nf fields S cval env phi ctx w prog d q r.
   source_nestedTelescopeSteps S cval env phi ctx w prog d(CONS nf fields)q r <=>
   ?B:(num->V)->V. source_fieldAcc S cval env phi w q r B(source_readAt d nf) /\
    (!rho. source_smallAt S w(B rho)) /\ source_nestedBoundInvariant ctx prog d nf B /\
    source_nestedTelescopeSteps S cval env phi ctx w prog(SUC d)fields(source_shiftOcc q)
     (source_underBoth S cval env phi r(source_readAt d nf)))`;;
let SOURCE_FIELDS_BOUND_ON = new_definition
 `source_fieldsBoundOn S cval env phi w (r:(num->V)->(num->V)->bool) fs <=> !rho rho'. r rho rho' ==> ~(w=0) ==>
   source_fieldBounds S cval env phi rho w fs`;;
let SOURCE_FIELDS_BOUND_ON_TAIL = prove
 (`!S cval env phi w r A fs. source_fieldsBoundOn S cval env phi w r(CONS A fs) ==>
   source_fieldsBoundOn S cval env phi w(source_underBoth S cval env phi r A)fs`,
  REWRITE_TAC[SOURCE_FIELDS_BOUND_ON;SOURCE_FIELD_BOUNDS;SOURCE_UNDER_BOTH] THEN MESON_TAC[]);;
let SOURCE_TELE_ACC_REINDEX = prove
 (`!fs S cval env phi w af l bf l' q r.
   (!n rho. af(l+n)rho=bf(l'+n)rho) /\ source_teleAcc S cval env phi w af l q r fs ==>
   source_teleAcc S cval env phi w bf l' q r fs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_TELE_ACC];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "tail_reindex") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_TELE_ACC] THEN DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "indices")STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(af:num->(num->V)->V)l=(bf:num->(num->V)->V)l'` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `rho:num->V` THEN
    USE_THEN "indices"(MP_TAC o SPECL[`0`;`rho:num->V`]) THEN REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `(af:num->(num->V)->V)l=(bf:num->(num->V)->V)l'`]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tail_reindex"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `w:num`;`af:num->(num->V)->V`;`SUC l`;`bf:num->(num->V)->V`;`SUC l'`;`source_shiftOcc q`;
   `source_underBoth S cval env phi r h`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`n:num`;`rho:num->V`] THEN
    USE_THEN "indices"(MP_TAC o SPECL[`SUC n`;`rho:num->V`]) THEN REWRITE_TAC[ADD_CLAUSES];REWRITE_TAC[]]);;
let SOURCE_BOUND_PUSH = new_recursive_definition num_RECURSION
 `(!B:(num->V)->V. !af:num->(num->V)->V. source_boundPush B af 0=B) /\
  (!B:(num->V)->V. !af:num->(num->V)->V. !i. source_boundPush B af(SUC i)=af i)`;;
let source_nested_telescope_steps_theorems=[
 "SOURCE_FIELDS_BOUND_ON_TAIL",SOURCE_FIELDS_BOUND_ON_TAIL;
 "SOURCE_TELE_ACC_REINDEX",SOURCE_TELE_ACC_REINDEX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED TELESCOPE STEPS VERIFIED] %s\n%!" name)source_nested_telescope_steps_theorems;;
