(* A single node's strengthened LFP induction, with induction only on strictly
   deeper nodes. The same fitted constructor spine is transported to truth. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_nested_data;;
open Set_model_nested_kit;;
open Set_model_nested_calls;;
let C_NEST_STEP = new_definition
 `c_nestStep (C:A set_core) count cl (fr:num->F) pred enc P <=>
   !b m idx j xs. b<count /\ m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
    c_ncFit(cl b)(fr b)(c_ncCarrier C(cl b)(fr b))m idx j xs /\
    (!u. c_mem C u(pred b m idx j xs) ==> P u) ==> P(enc b m idx(c_ncInj(cl b)m j xs))`;;
let C_NEST_CLAIM_STEP = prove
 (`!C count cl fr dp D Adm pred enc P b.
   SetTheoryCore(C:A set_core) /\ c_nestKit C count cl (fr:num->F) dp D Adm pred enc /\
   c_nestStep C count cl fr pred enc P /\ b<count /\
   (!b'. b'<count /\ dp b<dp b' ==> c_nestClaim C cl fr Adm enc P b') ==>
   c_nestClaim C cl fr Adm enc P b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_NEST_CLAIM] THEN
  MAP_EVERY X_GEN_TAC[`G:num->num->A->A->bool`;`rho:F`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_ncOk (C:A set_core)((cl:num->(A,F)c_nest_clause)b)(rho:F)` ASSUME_TAC THENL
   [UNDISCH_TAC `c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc` THEN
    REWRITE_TAC[C_NEST_KIT] THEN DISCH_THEN(fun th->MP_TAC(SPECL
      [`b:num`;`G:num->num->A->A->bool`;`rho:F`](List.nth(CONJUNCTS th)1))) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC C_NC_INDUCTION THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`idx:A`;`j:num`;`xs:A list`] THEN STRIP_TAC THEN
  ABBREV_TAC `Y=c_sepTuple (C:A set_core)(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))(c_ncOp(cl b)rho)
    (c_nestGood C cl (fr:num->F) enc P b)` THEN
  SUBGOAL_THEN `c_ncFit((cl:num->(A,F)c_nest_clause)b)(rho:F)(Y:num->A)m idx j xs` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `c_inTupleSpace (C:A set_core)(c_ncLevel((cl:num->(A,F)c_nest_clause)b))(c_ncWidth(cl b))(c_ncIndices(cl b))Y` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN ASM_SIMP_TAC[C_SEPTUPLE_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `!m' idx' y. m'<c_ncWidth(cl b) /\ c_mem (C:A set_core)idx'(c_ncIndices(cl b)m') /\
    c_mem C y(c_app C(Y m')idx') ==> c_nestGood C cl (fr:num->F) enc P b m' idx' y` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN ASM_MESON_TAC[C_NEST_SEP_GOOD];ALL_TAC] THEN
  SUBGOAL_THEN `c_ncFit(cl b)((fr:num->F)b)(c_ncCarrier (C:A set_core)(cl b)(fr b))m idx j xs` ASSUME_TAC THENL
   [UNDISCH_TAC `c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc` THEN
    REWRITE_TAC[C_NEST_KIT] THEN DISCH_THEN(fun th->MP_TAC(SPECL
      [`b:num`;`G:num->num->A->A->bool`;`rho:F`;`Y:num->A`;`m:num`;`idx:A`;`j:num`;`xs:A list`]
      (List.nth(CONJUNCTS th)2))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[C_NEST_GOOD];
      EXPAND_TAC "Y" THEN MATCH_MP_TAC C_NEST_SEP_TRUE_LE THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[C_NEST_GOOD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC C_NC_INJ_MEM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[C_NEST_KIT_TRUE];ALL_TAC] THEN
  SUBGOAL_THEN `!u:A. c_mem C u((pred:num->num->A->num->A list->A)b m idx j xs) ==> P u` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[`C:A set_core`;`count:num`;`cl:num->(A,F)c_nest_clause`;`fr:num->F`;`dp:num->num`;`D:num`;
     `Adm:num->(num->num->A->A->bool)->F->bool`;`pred:num->num->A->num->A list->A`;
     `enc:num->num->A->A->A`;`P:A->bool`;`b:num`;`G:num->num->A->A->bool`;`rho:F`;`Y:num->A`;
     `m:num`;`idx:A`;`j:num`;`xs:A list`]C_NEST_CALLS_GOOD) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `c_nestStep (C:A set_core) count cl (fr:num->F) pred enc P` THEN
  REWRITE_TAC[C_NEST_STEP] THEN DISCH_THEN(MP_TAC o SPECL[`b:num`;`m:num`;`idx:A`;`j:num`;`xs:A list`]) THEN
  ASM_REWRITE_TAC[]);;
let set_model_nested_step_theorems=["C_NEST_CLAIM_STEP",C_NEST_CLAIM_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED STEP VERIFIED] %s\n%!" name)set_model_nested_step_theorems;;
