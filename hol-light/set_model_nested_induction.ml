(* True frames become admissible from the shallower true nodes. This second,
   ascending depth induction closes NestRec's strengthened recursion proof. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_nested_data;;
open Set_model_nested_kit;;
open Set_model_nested_calls;;
open Set_model_nested_step;;
open Set_model_nested_depth;;
let C_NEST_TRUE_STEP = prove
 (`!C count cl fr dp D Adm pred enc P b.
   c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc /\ b<count /\
   c_nestClaim C cl fr Adm enc P b /\
   (!b' m idx y. b'<count /\ dp b'<dp b /\ m<c_ncWidth(cl b') /\
     c_mem C idx(c_ncIndices(cl b')m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b')(fr b')m)idx) ==>
     c_nestGood C cl fr enc P b' m idx y) ==>
   !m idx y. m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
     c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) ==> c_nestGood C cl fr enc P b m idx y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = (\b' m idx y. b'<count /\ dp b'<dp b /\ m<c_ncWidth(cl b') /\
    c_mem (C:A set_core)idx(c_ncIndices(cl b')m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b')((fr:num->F)b')m)idx))` THEN
  SUBGOAL_THEN `(Adm:num->(num->num->A->A->bool)->F->bool)b G(fr b)` ASSUME_TAC THENL
   [UNDISCH_TAC `c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc` THEN
    REWRITE_TAC[C_NEST_KIT] THEN DISCH_THEN(fun th->MP_TAC(SPECL[`b:num`;`G:num->num->A->A->bool`](List.nth(CONJUNCTS th)4))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `c_nestClaim (C:A set_core) cl (fr:num->F) Adm enc P b` THEN REWRITE_TAC[C_NEST_CLAIM] THEN
  DISCH_THEN(MP_TAC o SPECL[`G:num->num->A->A->bool`;`(fr:num->F)b`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "G" THEN ASM_REWRITE_TAC[]);;
let C_NEST_TRUE_GOOD = prove
 (`!C count cl fr dp D Adm pred enc P.
   SetTheoryCore(C:A set_core) /\ c_nestKit C count cl (fr:num->F) dp D Adm pred enc /\
   c_nestStep C count cl fr pred enc P ==>
   !b m idx y. b<count /\ m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
     c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) ==> c_nestGood C cl fr enc P b m idx y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b. b<count ==> c_nestClaim (C:A set_core) cl (fr:num->F) Adm enc P b` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[`C:A set_core`;`count:num`;`cl:num->(A,F)c_nest_clause`;`fr:num->F`;
     `dp:num->num`;`D:num`;`Adm:num->(num->num->A->A->bool)->F->bool`;
     `pred:num->num->A->num->A list->A`;`enc:num->num->A->A->A`;`P:A->bool`]C_NEST_CLAIMS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!n:num. !b. b<count /\ dp b=n ==> !m idx y. m<c_ncWidth(cl b) /\
    c_mem (C:A set_core)idx(c_ncIndices(cl b)m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b)((fr:num->F)b)m)idx) ==>
    c_nestGood C cl fr enc P b m idx y` ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "depthIH") THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL[`C:A set_core`;`count:num`;`cl:num->(A,F)c_nest_clause`;`fr:num->F`;
     `dp:num->num`;`D:num`;`Adm:num->(num->num->A->A->bool)->F->bool`;
     `pred:num->num->A->num->A list->A`;`enc:num->num->A->A->A`;`P:A->bool`;`b:num`]C_NEST_TRUE_STEP) THEN
    ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC[`b':num`;`m:num`;`idx:A`;`y:A`] THEN STRIP_TAC THEN
    USE_THEN "depthIH"(MP_TAC o SPEC `(dp:num->num)b'`) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[];DISCH_THEN(MP_TAC o SPEC `b':num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL[`m:num`;`idx:A`;`y:A`]) THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;
let C_NEST_INDUCTION = prove
 (`!C count cl fr dp D Adm pred enc P.
   SetTheoryCore(C:A set_core) /\ c_nestKit C count cl (fr:num->F) dp D Adm pred enc /\
   c_nestStep C count cl fr pred enc P ==>
   !b m idx y. b<count /\ m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
     c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) ==> P(enc b m idx y)`,
  MESON_TAC[C_NEST_TRUE_GOOD;C_NEST_GOOD]);;
let set_model_nested_induction_theorems=[
 "C_NEST_TRUE_STEP",C_NEST_TRUE_STEP;
 "C_NEST_TRUE_GOOD",C_NEST_TRUE_GOOD;
 "C_NEST_INDUCTION",C_NEST_INDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED INDUCTION VERIFIED] %s\n%!" name)set_model_nested_induction_theorems;;
