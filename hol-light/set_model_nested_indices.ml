(* A clause's index sets may be pinned at the true frame. Only live
   components need agree; the operator and injection are unchanged. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_nested_clause;;
let C_NEST_INDEX_SPACES = prove
 (`!C w k is js. (!m. m<k ==> is m=js m) ==>
   (!X. c_inTupleSpace (C:A set_core) w k is X <=> c_inTupleSpace C w k js X) /\
   (!X Y. c_tupleLe C k is X Y <=> c_tupleLe C k js X Y)`,
  REWRITE_TAC[c_inTupleSpace;c_tupleLe] THEN MESON_TAC[]);;
let C_SCLAUSE_INDEX_TRANSFER = prove
 (`!C w k is js op fit inj.
   (!m. m<k ==> is m=js m) /\ c_sClause (C:A set_core) w k is op fit inj ==>
   c_sClause C w k js op fit inj`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`C:A set_core`;`w:num`;`k:num`;`is:num->A`;`js:num->A`]C_NEST_INDEX_SPACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `c_sClause (C:A set_core) w k is op fit inj` THEN
  REWRITE_TAC[c_sClause;c_monoTuple;c_mapsTuple;c_isClosedTuple] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN X_GEN_TAC `X:num->A` THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`m:num`;`idx:A`;`x:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(is:num->A)m=js m` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
let set_model_nested_indices_theorems=[
 "C_NEST_INDEX_SPACES",C_NEST_INDEX_SPACES;
 "C_SCLAUSE_INDEX_TRANSFER",C_SCLAUSE_INDEX_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED INDICES VERIFIED] %s\n%!" name)set_model_nested_indices_theorems;;
