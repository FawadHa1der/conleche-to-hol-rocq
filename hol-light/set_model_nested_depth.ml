(* Bounded descending depth discharges the deeper-node premise of the local
   least-fixed-point induction. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_nested_data;;
open Set_model_nested_kit;;
open Set_model_nested_calls;;
open Set_model_nested_step;;
let C_NEST_REVERSE_DEPTH = prove
 (`!a b D. a<b /\ b<D ==> D-b<D-a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `D-a+a=D /\ D-b+b=D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUB_ADD;LT_IMP_LE;LT_TRANS];ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM(SPECL[`D-b`;`D-a`;`b:num`]LT_ADD_RCANCEL)] THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV[GSYM(ASSUME `D-a+a=D`)] THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let C_NEST_CLAIMS = prove
 (`!C count cl fr dp D Adm pred enc P.
   SetTheoryCore(C:A set_core) /\ c_nestKit C count cl (fr:num->F) dp D Adm pred enc /\
   c_nestStep C count cl fr pred enc P ==>
   !b. b<count ==> c_nestClaim C cl fr Adm enc P b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b:num. b<count ==> dp b<D` ASSUME_TAC THENL
   [UNDISCH_TAC `c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc` THEN
    REWRITE_TAC[C_NEST_KIT] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);ALL_TAC] THEN
  SUBGOAL_THEN `!n b. b<count /\ D-dp b<=n ==> c_nestClaim (C:A set_core) cl (fr:num->F) Adm enc P b`
   ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `b:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `dp(b:num)<D` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[LE;SUB_EQ_0;NOT_LE]];
      X_GEN_TAC `b:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL[`C:A set_core`;`count:num`;`cl:num->(A,F)c_nest_clause`;`fr:num->F`;
       `dp:num->num`;`D:num`;`Adm:num->(num->num->A->A->bool)->F->bool`;
       `pred:num->num->A->num->A list->A`;`enc:num->num->A->A->A`;`P:A->bool`;`b:num`]C_NEST_CLAIM_STEP) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `b':num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `dp(b':num)<D` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[C_NEST_REVERSE_DEPTH;LTE_TRANS;LT_SUC_LE]]];
    ASM_MESON_TAC[LE_REFL]]);;
let set_model_nested_depth_theorems=["C_NEST_REVERSE_DEPTH",C_NEST_REVERSE_DEPTH;"C_NEST_CLAIMS",C_NEST_CLAIMS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED DEPTH VERIFIED] %s\n%!" name)set_model_nested_depth_theorems;;
