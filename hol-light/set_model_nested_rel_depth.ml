(* Bounded descending depth discharges the deeper-node premise of the local
   least-fixed-point induction. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_nested_data;;
open Set_model_nested_rel_kit;;
open Set_model_nested_rel_calls;;
open Set_model_nested_rel_step;;
open Set_model_nested_depth;;
let C_NEST_REL_CLAIMS = prove
 (`!C count cl fr dp D Adm pred rel P.
   SetTheoryCore(C:A set_core) /\ c_nestRelKit C count cl (fr:num->F) dp D Adm pred rel /\
   c_nestRelStep C count cl fr pred rel P ==>
   !b. b<count ==> c_nestRelClaim C cl fr Adm rel P b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b:num. b<count ==> dp b<D` ASSUME_TAC THENL
   [UNDISCH_TAC `c_nestRelKit (C:A set_core) count cl (fr:num->F) dp D Adm pred rel` THEN
    REWRITE_TAC[C_NEST_REL_KIT] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);ALL_TAC] THEN
  SUBGOAL_THEN `!n b. b<count /\ D-dp b<=n ==> c_nestRelClaim (C:A set_core) cl (fr:num->F) Adm rel P b`
   ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `b:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `dp(b:num)<D` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[LE;SUB_EQ_0;NOT_LE]];
      X_GEN_TAC `b:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL[`C:A set_core`;`count:num`;`cl:num->(A,F)c_nest_clause`;`fr:num->F`;
       `dp:num->num`;`D:num`;`Adm:num->(num->num->A->A->bool)->F->bool`;
       `pred:num->num->A->num->A list->A->A`;`rel:num->num->A->A->A->bool`;`P:A->bool`;`b:num`]C_NEST_REL_CLAIM_STEP) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `b':num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `dp(b':num)<D` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[C_NEST_REVERSE_DEPTH;LTE_TRANS;LT_SUC_LE]]];
    ASM_MESON_TAC[LE_REFL]]);;
let set_model_nested_rel_depth_theorems=["C_NEST_REL_CLAIMS",C_NEST_REL_CLAIMS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED REL DEPTH VERIFIED] %s\n%!" name)set_model_nested_rel_depth_theorems;;
