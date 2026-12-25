(** Isolate every possible publisher of an environment row, including
    temporary updates, erasures and the final descending index pass.
    Every other function is checked on all six bank footprints. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaCheckerSourceProgram AguaLProtectedArray
  AguaLPendingNameFrame AguaLPendingNameFields.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRestoreBridgeBanks.
Local Notation P := AguaCheckerSourceProgram.
Local Notation banks := AguaLPendingNameFrame.banks.
Local Notation Row := AguaLPendingNameFields.Row.

Definition stable f := negb (existsb (String.eqb f)
  ["env_row_set";"env_erase";"env_push";"env_pop_temp";"index_promoted";
   "erase_installed";"promote_new_consts";"promote_new";"is_some";"is_none";
   "class_fe_r_go";"class_fe_r";"gen_rec_check_pop_all";"gen_rec_check";
   "check_block_rec";"check_block_tail_rec";"check_block_tail";"check_block_pass";
   "check_block_inds";"check_block";"cons_block_inds";"cons_block_ctors";
   "cons_block_recs_tf";"cons_block_recs_push";"cons_sum_ctors";
   "install_basis_decl";"install_basis_decls";"check_basis_decl";
   "check_ind_decl";"check_defn_val";"check_opaque_val";"check_thm_val";
   "check_decl_axiom";"check_decl_quot";"check_decl_thm";"check_decl_defn";
   "check_decl_opaque";"check_decl";"install_value";"install_step_go";"install_step";
   "install_decl_step";"install_fold_next";"install_fold_go";"check_a";"check"]).

Definition permitted (e : string * fundecl) := negb (stable (fst e)) ||
  forallb (fun a => arraySafeb a stable (body (snd e))) banks.
Definition policy (p : program) := forallb permitted p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.

Lemma closed p : policy p = true -> forall a, In a banks -> ArrayClosed a stable p.
Proof.
  induction p as [|[name code] rest IH];intros All a InBank f fd Good Find;[discriminate|].
  cbn [policy forallb] in All.
  apply andb_true_iff in All as [Head Tail].
  unfold permitted in Head. cbn [fst snd] in Head.
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:E.
  - injection Find as Same. subst fd. apply String.eqb_eq in E. subst f.
    rewrite Good in Head. cbn [negb orb] in Head.
    rewrite forallb_forall in Head. exact (Head a InBank).
  - exact (IH Tail a InBank f fd Good Find).
Qed.

Local Opaque AguaCheckerSourceProgram W U exec invoke run.
Theorem earlier k f args m values t :
  stable f = true ->
  run P k f args m = Ok (values,t) ->
  forall q, Row t q -> Row m q.
Proof.
  intros Safe Call q (a & h & stamp & Bank & Read & Present & Ptr).
  pose proof (call_array_preserved a stable P k f args _ _ _
    (closed _ checked a Bank) Safe
    (from_run _ _ _ _ _ _ Call) (tier0 a) eq_refl) as Same.
  cbn [heap] in Same.
  exists a,h,stamp. unfold ld64 in Read,Ptr. rewrite Same in Read,Ptr.
  exact (conj Bank (conj Read (conj Present Ptr))).
Qed.
End AguaLPendingRuleRestoreBridgeBanks.
Print Assumptions ConLeche.AguaLPendingRuleRestoreBridgeBanks.AguaLPendingRuleRestoreBridgeBanks.checked
  ConLeche.AguaLPendingRuleRestoreBridgeBanks.AguaLPendingRuleRestoreBridgeBanks.closed
  ConLeche.AguaLPendingRuleRestoreBridgeBanks.AguaLPendingRuleRestoreBridgeBanks.earlier.
