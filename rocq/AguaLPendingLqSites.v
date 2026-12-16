(** Reject the statement paths outside the core that can change LQ
    directly. The remaining procedures are closed under calls, treating
    lvl_eq_c as a distinguished leaf. There are four possible call
    sites, with their exact level expressions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLProtectedArray
  AguaLProtectedControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLProtectedArray AguaLProtectedControlCell.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqSites.

Definition core name := negb (existsb (String.eqb name)
  ["block_parts";"block_shape";"block_shape_build";"block_shape_tail";
   "block_shape_with_sort";"check";"check_a";"check_abs_ctor_sorts";
   "check_abs_ctor_sorts_all";"check_abs_ctor_sorts_one";"check_b";"check_block";
   "check_block_agree";"check_block_agree_one";"check_block_classes";
   "check_block_ctors";"check_block_ctors_go";"check_block_ctors_one";
   "check_block_idx_sorts";"check_block_idx_sorts_one";"check_block_inds";
   "check_block_pass";"check_block_positivity";"check_block_rec";"check_block_tail";
   "check_block_tail_rec";"check_decl";"check_decl_thm";"check_field_sort_bound";
   "check_ind_decl";"check_pending";"check_pending_go";"check_pending_next";
   "check_struct_field_sorts_i";"check_struct_field_sorts_i_go";"check_sum_ctor";
   "check_sum_ctor_tail";"check_sum_ctors";"check_thm_val";"check_value_group";
   "class_majors";"class_recs_rules_ok";"class_recs_rules_ok_go";"class_rule_ok";
   "class_rules_ok";"class_rules_ok_one";"flush_caches";"gen_rec_check";
   "install_decl_step";"install_fold_go";"install_fold_next";"install_step";
   "install_step_go";"is_none";"is_some";"lq_clear";"lq_put";"lvl_eq_c";
   "lvl_eq_fueled";"lvl_eq_rec";"lvl_eq_true";"nest_cont";"nest_cont_key";
   "nest_cont_new";"nest_ctors";"nest_ctors_one";"nest_ctors_walk";"nest_fields";
   "nest_frame";"nest_grow_group";"nest_inst_type";"nest_pos";"nest_pos_app";
   "nest_pos_bind";"nest_root";"nest_seeds";"scratch_drop";"target_major_of";
   "target_major_of_const";"target_major_of_outside";"target_major_of_outside_tail"]).

Definition field i := Ld64 136 (Binary BAdd (Var i) (Const (W 8))).

Inductive Site : string -> expr -> expr -> Prop :=
| Fire : Site "fire_ok" (field 0) (Var 3)
| Projection : Site "infer_proj_at" (field 7) (Var 13)
| Irrelevance : Site "proof_irrel_half" (Var 9) (Var 10)
| Sorts : Site "quick_sort" (Var 3) (Var 4).

Definition left_ok owner a j :=
  match a with
  | Ld64 n (Binary BAdd (Var i) (Const w)) =>
      Nat.eqb n 136 && X64Words.eqb w (W 8) &&
      ((String.eqb owner "fire_ok" && Nat.eqb i 0 && Nat.eqb j 3) ||
       (String.eqb owner "infer_proj_at" && Nat.eqb i 7 && Nat.eqb j 13))
  | Var i =>
      (String.eqb owner "proof_irrel_half" && Nat.eqb i 9 && Nat.eqb j 10) ||
      (String.eqb owner "quick_sort" && Nat.eqb i 3 && Nat.eqb j 4)
  | _ => false
  end.
Definition approved owner args :=
  match args with [a;b] => match b with Var j => left_ok owner a j | _ => false end
                | _ => false end.

Local Ltac identify H :=
  apply orb_true_iff in H; destruct H as [Branch|Branch];
  apply andb_true_iff in Branch as [Prefix J]; apply andb_true_iff in Prefix as [Owner LeftIndex];
  apply String.eqb_eq in Owner; apply Nat.eqb_eq in LeftIndex; apply Nat.eqb_eq in J;
  subst; (eexists; eexists; split; [reflexivity|constructor]).

Lemma approved_site owner args :
  approved owner args = true -> exists a b, args = [a;b] /\ Site owner a b.
Proof.
  destruct args as [|a [|b [|c rest]]]; intro H; try discriminate H.
  destruct b as [w|j|op u v|n e|n e|n|n|test u v|table e|g|n t e|n t|src e|n t e|n t e high];
    try discriminate H.
  destruct a as [w|i|op u v|n e|n e|n|n|test u v|table e|g|n t e|n t|src e|n t e|n t e high];
    try discriminate H.
  - cbn [approved left_ok] in H. identify H.
  - destruct e as [w|i|op u v|n' e|n' e|n'|n'|test u v|table e|g|n' t e|n' t|src e|n' t e|n' t e high];
      try discriminate H.
    destruct op; try discriminate H.
    destruct u; try discriminate H.
    destruct v; try discriminate H.
    cbn [approved left_ok] in H. apply andb_true_iff in H as [Fields Pair].
    apply andb_true_iff in Fields as [Index W8]. apply Nat.eqb_eq in Index.
    apply X64Words.eqb_spec in W8. subst. identify Pair.
Qed.

Definition primitive c :=
  arraySafeb 105 (fun _ => false) c && controlSafeb (W 116) (fun _ => false) c.

Fixpoint safe owner (c : stmt) {struct c} :=
  match c with
  | Call _ f args => if String.eqb f "lvl_eq_c" then approved owner args else core f
  | Seq a b | Ite _ a b => safe owner a && safe owner b
  | While _ a => safe owner a
  | _ => primitive c
  end.
Definition check (p : program) :=
  forallb (fun e => negb (core (fst e)) || safe (fst e) (body (snd e))) p.

Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma closed p :
  check p = true -> forall name fd, core name = true -> lookup p name = Some fd ->
  safe name (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Theorem roots : core "infer" = true /\ core "whnf" = true /\ core "defeq" = true.
Proof. vm_compute; repeat split; reflexivity. Qed.
End AguaLPendingLqSites.
Print Assumptions
  AguaLPendingLqSites.checked
  AguaLPendingLqSites.approved_site
  AguaLPendingLqSites.closed
  AguaLPendingLqSites.roots.
