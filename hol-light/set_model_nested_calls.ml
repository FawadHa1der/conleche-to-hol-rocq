(* The strengthened predicate covers each of NestRec's three actual call
   origins. Deeper-node induction is kept separate from the local LFP step. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_nested_data;;
open Set_model_nested_kit;;
let C_NEST_CLAIM = new_definition
 `c_nestClaim (C:A set_core) cl (fr:num->F) Adm enc P b <=>
   !G rho. (!b' m idx y. G b' m idx y ==> c_nestGood C cl fr enc P b' m idx y) /\ Adm b G rho ==>
   !m idx y. m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
    c_mem C y(c_app C(c_ncCarrier C(cl b)rho m)idx) ==> c_nestGood C cl fr enc P b m idx y`;;
let C_NEST_CALLS_GOOD = prove
 (`!C count cl fr dp D Adm pred enc P b G rho Y m idx j xs.
   c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc /\ b<count /\
   (!b' m' idx' y. G b' m' idx' y ==> c_nestGood C cl fr enc P b' m' idx' y) /\
   (!m' idx' y. m'<c_ncWidth(cl b) /\ c_mem C idx'(c_ncIndices(cl b)m') /\
     c_mem C y(c_app C(Y m')idx') ==> c_nestGood C cl fr enc P b m' idx' y) /\
   (!b'. b'<count /\ dp b<dp b' ==> c_nestClaim C cl fr Adm enc P b') /\
   Adm b G rho /\ c_inTupleSpace C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))Y /\
   m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\ c_ncFit(cl b)rho Y m idx j xs ==>
   !u. c_mem C u(pred b m idx j xs) ==> P u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  UNDISCH_TAC `c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc` THEN
  REWRITE_TAC[C_NEST_KIT] THEN
  DISCH_THEN(fun th->MP_TAC(SPECL[`b:num`;`G:num->num->A->A->bool`;`rho:F`;`Y:num->A`;`m:num`;`idx:A`;`j:num`;`xs:A list`;`u:A`](List.nth(CONJUNCTS th)3))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b':num`(X_CHOOSE_THEN `m':num`
   (X_CHOOSE_THEN `idx':A`(X_CHOOSE_THEN `y:A`
    (fun th -> let parts=CONJUNCTS th in MAP_EVERY ASSUME_TAC(butlast parts) THEN MP_TAC(last parts)))))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rho':F` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[C_NEST_GOOD];ASM_MESON_TAC[C_NEST_GOOD];ALL_TAC] THEN
  SUBGOAL_THEN `c_nestClaim (C:A set_core) cl (fr:num->F) Adm enc P b'` MP_TAC THENL
   [ASM_MESON_TAC[];REWRITE_TAC[C_NEST_CLAIM] THEN
    DISCH_THEN(MP_TAC o SPECL[`c_nestAddOwn (C:A set_core) G b(c_ncWidth((cl:num->(A,F)c_nest_clause)b))(c_ncIndices(cl b))Y`;`rho':F`])] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[C_NEST_ADD_OWN] THEN ASM_MESON_TAC[];
   DISCH_THEN(MP_TAC o SPECL[`m':num`;`idx':A`;`y:A`]) THEN ASM_REWRITE_TAC[C_NEST_GOOD] THEN ASM_MESON_TAC[]]);;
let set_model_nested_calls_theorems=["C_NEST_CALLS_GOOD",C_NEST_CALLS_GOOD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED CALLS VERIFIED] %s\n%!" name)set_model_nested_calls_theorems;;
