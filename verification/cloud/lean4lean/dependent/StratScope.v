(** Decidable side conditions for erasing one declaration. *)
From Stdlib Require Import Bool.
From Joint Require Export StratEraseRaw.
From Joint Require Import EquationsCheck.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition levelsScoped U := forallb (levelScoped U).

Lemma levelsScoped_iff U ls :
  levelsScoped U ls = true <-> Forall (vlevel_wf U) ls.
Proof.
  unfold levelsScoped. rewrite Forall_forall, forallb_forall.
  split; intros h a ha; apply levelScoped_iff; now apply h.
Qed.

Definition validInstances ci U :=
  forallb (fun ls => levelsScoped U ls && Nat.eqb (length ls) (vc_uvars ci)).

Lemma validInstances_iff ci U V :
  validInstances ci U V = true <-> ac_verts_valid ci U V.
Proof.
  unfold validInstances, ac_verts_valid. rewrite Forall_forall, forallb_forall.
  split; intros h a ha.
  - specialize (h a ha). now rewrite andb_true_iff, levelsScoped_iff, Nat.eqb_eq in h.
  - rewrite andb_true_iff, levelsScoped_iff, Nat.eqb_eq. exact (h a ha).
Qed.

Fixpoint scopedTerm U d x :=
  match x with
  | VBVar i => Nat.ltb i d
  | VSort u => levelScoped U u
  | VConst _ us => levelsScoped U us
  | VApp f a => scopedTerm U d f && scopedTerm U d a
  | VLam A b | VForallE A b => scopedTerm U d A && scopedTerm U (S d) b
  end.

Lemma scopedTerm_iff U d x :
  scopedTerm U d x = true <-> vclosedN d x /\ vlevelWF U x.
Proof.
  revert d. induction x; intro d; cbn [scopedTerm vclosedN vlevelWF].
  - rewrite Nat.ltb_lt. tauto.
  - rewrite levelScoped_iff. tauto.
  - rewrite levelsScoped_iff. tauto.
  - rewrite andb_true_iff, IHx1, IHx2. tauto.
  - rewrite andb_true_iff, IHx1, IHx2. tauto.
  - rewrite andb_true_iff, IHx1, IHx2. tauto.
Qed.

Fixpoint scopedContext U G :=
  match G with
  | [] => true
  | A :: D => scopedContext U D && scopedTerm U (length D) A
  end.

Lemma scopedContext_iff U G :
  scopedContext U G = true <-> VCtxClosed G /\ VCtxLevelWF U G.
Proof.
  induction G; cbn [scopedContext VCtxClosed VCtxLevelWF]; [tauto|].
  rewrite andb_true_iff, IHG, scopedTerm_iff. tauto.
Qed.

Definition scopedQuery U G x y :=
  scopedContext U G && scopedTerm U (length G) x && scopedTerm U (length G) y.

Lemma scopedQuery_iff U G x y :
  scopedQuery U G x y = true <-> ScopeCheck U G x y.
Proof.
  unfold scopedQuery, ScopeCheck.
  rewrite !andb_true_iff, scopedContext_iff, !scopedTerm_iff. tauto.
Qed.

Print Assumptions validInstances_iff.
Print Assumptions scopedQuery_iff.
