(** Reflection of machine heads across a raw weakening. Every observed
    head is stable under simultaneous substitution, including a ready
    recursor and a constructor with its field. Instantiate this result
    with a left inverse of the lift. Its arbitrary terms for missing
    variables do not need types, since the statement is operational. *)
From Cancel Require Export Cancel.
Set Implicit Arguments.
Unset Strict Implicit.

Definition subst_head (s : VSubst) (h : Head) :=
  match h with
  | HPi A B => HPi (vsubst s A) (vsubst (vsubst_lift s) B)
  | HLam b => HLam (vsubst (vsubst_lift s) b)
  | HReady g => HReady (vsubst s g)
  | HTag p => HTag (vsubst s p)
  | _ => h
  end.

Lemma wh_subst s X h : Wh X h -> Wh (vsubst s X) (subst_head s h).
Proof.
  induction 1; cbn [vsubst subst_head] in *; try solve [constructor].
  - exact (wh_tag _ IHWh).
  - exact (wh_m _ IHWh).
  - exact (wh_f _ IHWh).
  - exact (wh_iota IHWh1 IHWh2 IHWh3).
  - rewrite vsubst_vinst in IHWh2. exact (wh_beta IHWh1 IHWh2).
Qed.

Definition drop n k := vlift_inv (vlift_consN (vlift_skipN VLRefl n) k).

Lemma drop_lift n k X : vsubst (drop n k) (vliftN n k X) = X.
Proof.
  unfold drop. rewrite vliftN_vsubst, (vsubst_ext X (vlift_l_inv_eq _)), vsubst_id_eq.
  reflexivity.
Qed.

Theorem unlift n k X h : Wh (vliftN n k X) h -> Wh X (subst_head (drop n k) h).
Proof.
  intro observed. pose proof (wh_subst (drop n k) observed) as step.
  now rewrite drop_lift in step.
Qed.

Theorem unlift_pi n k X A B : Wh (vliftN n k X) (HPi A B) ->
  exists C D, Wh X (HPi C D).
Proof. intro observed. eexists. eexists. exact (unlift observed). Qed.

Print Assumptions wh_subst.
Print Assumptions drop_lift.
Print Assumptions unlift.
Print Assumptions unlift_pi.
