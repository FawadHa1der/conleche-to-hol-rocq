(* True frames become admissible from the shallower true nodes. This second,
   ascending depth induction closes NestRec's strengthened recursion proof. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_nested_data;;
open Set_model_nested_rel_kit;;
open Set_model_nested_rel_calls;;
open Set_model_nested_rel_step;;
open Set_model_nested_rel_depth;;
let C_NEST_REL_TRUE_STEP = prove
 (`!C count cl fr dp D Adm pred rel P b.
   c_nestRelKit (C:A set_core) count cl (fr:num->F) dp D Adm pred rel /\ b<count /\
   c_nestRelClaim C cl fr Adm rel P b /\
   (!b' m idx y. b'<count /\ dp b'<dp b /\ m<c_ncWidth(cl b') /\
     c_mem C idx(c_ncIndices(cl b')m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b')(fr b')m)idx) ==>
     c_nestRelGood C cl fr rel P b' m idx y) ==>
   !m idx y. m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
     c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) ==> c_nestRelGood C cl fr rel P b m idx y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = (\b' m idx y. b'<count /\ dp b'<dp b /\ m<c_ncWidth(cl b') /\
    c_mem (C:A set_core)idx(c_ncIndices(cl b')m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b')((fr:num->F)b')m)idx))` THEN
  SUBGOAL_THEN `(Adm:num->(num->num->A->A->bool)->F->bool)b G(fr b)` ASSUME_TAC THENL
   [UNDISCH_TAC `c_nestRelKit (C:A set_core) count cl (fr:num->F) dp D Adm pred rel` THEN
    REWRITE_TAC[C_NEST_REL_KIT] THEN DISCH_THEN(fun th->MP_TAC(SPECL[`b:num`;`G:num->num->A->A->bool`](List.nth(CONJUNCTS th)4))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `c_nestRelClaim (C:A set_core) cl (fr:num->F) Adm rel P b` THEN REWRITE_TAC[C_NEST_REL_CLAIM] THEN
  DISCH_THEN(MP_TAC o SPECL[`G:num->num->A->A->bool`;`(fr:num->F)b`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "G" THEN ASM_REWRITE_TAC[]);;
let C_NEST_REL_TRUE_GOOD = prove
 (`!C count cl fr dp D Adm pred rel P.
   SetTheoryCore(C:A set_core) /\ c_nestRelKit C count cl (fr:num->F) dp D Adm pred rel /\
   c_nestRelStep C count cl fr pred rel P ==>
   !b m idx y. b<count /\ m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
     c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) ==> c_nestRelGood C cl fr rel P b m idx y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b. b<count ==> c_nestRelClaim (C:A set_core) cl (fr:num->F) Adm rel P b` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[`C:A set_core`;`count:num`;`cl:num->(A,F)c_nest_clause`;`fr:num->F`;
     `dp:num->num`;`D:num`;`Adm:num->(num->num->A->A->bool)->F->bool`;
     `pred:num->num->A->num->A list->A->A`;`rel:num->num->A->A->A->bool`;`P:A->bool`]C_NEST_REL_CLAIMS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!n:num. !b. b<count /\ dp b=n ==> !m idx y. m<c_ncWidth(cl b) /\
    c_mem (C:A set_core)idx(c_ncIndices(cl b)m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b)((fr:num->F)b)m)idx) ==>
    c_nestRelGood C cl fr rel P b m idx y` ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "depthIH") THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL[`C:A set_core`;`count:num`;`cl:num->(A,F)c_nest_clause`;`fr:num->F`;
     `dp:num->num`;`D:num`;`Adm:num->(num->num->A->A->bool)->F->bool`;
     `pred:num->num->A->num->A list->A->A`;`rel:num->num->A->A->A->bool`;`P:A->bool`;`b:num`]C_NEST_REL_TRUE_STEP) THEN
    ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC[`b':num`;`m:num`;`idx:A`;`y:A`] THEN STRIP_TAC THEN
    USE_THEN "depthIH"(MP_TAC o SPEC `(dp:num->num)b'`) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[];DISCH_THEN(MP_TAC o SPEC `b':num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL[`m:num`;`idx:A`;`y:A`]) THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;
let C_NEST_REL_INDUCTION = prove
 (`!C count cl fr dp D Adm pred rel P.
   SetTheoryCore(C:A set_core) /\ c_nestRelKit C count cl (fr:num->F) dp D Adm pred rel /\
   c_nestRelStep C count cl fr pred rel P ==>
   !b m idx y. b<count /\ m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\
     c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) ==> !u. rel b m idx y u ==> P u`,
  MESON_TAC[C_NEST_REL_TRUE_GOOD;C_NEST_REL_GOOD]);;
let set_model_nested_rel_induction_theorems=[
 "C_NEST_REL_TRUE_STEP",C_NEST_REL_TRUE_STEP;
 "C_NEST_REL_TRUE_GOOD",C_NEST_REL_TRUE_GOOD;
 "C_NEST_REL_INDUCTION",C_NEST_REL_INDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED REL INDUCTION VERIFIED] %s\n%!" name)set_model_nested_rel_induction_theorems;;
