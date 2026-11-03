(** Source expression frames, including hereditary annotations.  The range
    bound alone is insufficient: an fvar's type may only mention earlier
    fvars, and every such annotation must be closed in bound variables. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFrame.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts.
Definition WScoped d e := wscopedB d e = true.
Definition LeavesBounded e := forall l, In l (fvarLeaves e) -> bvarBound (snd l)=0.
Definition LeavesSub e' e := forall l, In l (fvarLeaves e') -> In l (fvarLeaves e).
Definition Frame d e := WScoped d e /\ bvarBound e=0 /\ LeavesBounded e.

Lemma bounded_spec : forall e k, looseBVarsBounded k e = true <-> bvarBound e <= k.
Proof.
  induction e; intro k; cbn [looseBVarsBounded bvarBound];
    try (split; intros; lia); try (rewrite Nat.ltb_lt; lia).
  - rewrite andb_true_iff,IHe1,IHe2; lia.
  - rewrite andb_true_iff,IHe1,IHe2; lia.
  - rewrite andb_true_iff,IHe1,IHe2; lia.
  - rewrite !andb_true_iff,IHe1,IHe2,IHe3; lia.
  - apply IHe.
Qed.
Lemma wscoped_mono : forall e d d', d <= d' -> WScoped d e -> WScoped d' e.
Proof.
  induction e; intros d d' hd h; cbn [WScoped wscopedB] in *; try reflexivity.
  - apply andb_true_iff in h as [hi ht]; apply andb_true_iff; split; [apply Nat.ltb_lt; apply Nat.ltb_lt in hi; lia|exact ht].
  - apply andb_true_iff in h as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 d d' hd ha)|exact (IHe2 d d' hd hb)].
  - apply andb_true_iff in h as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 d d' hd ha)|exact (IHe2 d d' hd hb)].
  - apply andb_true_iff in h as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 d d' hd ha)|exact (IHe2 d d' hd hb)].
  - apply andb_true_iff in h as [hab hc]; apply andb_true_iff in hab as [ha hb].
    apply andb_true_iff; split; [apply andb_true_iff; split|].
    + exact (IHe1 d d' hd ha).
    + exact (IHe2 d d' hd hb).
    + exact (IHe3 d d' hd hc).
  - exact (IHe d d' hd h).
Qed.
Lemma wscoped_range : forall e d, WScoped d e -> fvarRange e <= d.
Proof.
  induction e; intros d h; cbn [WScoped wscopedB fvarRange] in *; try lia.
  - apply andb_true_iff in h as [hi ht]; apply Nat.ltb_lt in hi; lia.
  - apply andb_true_iff in h as [ha hb]; specialize (IHe1 d ha); specialize (IHe2 d hb); lia.
  - apply andb_true_iff in h as [ha hb]; specialize (IHe1 d ha); specialize (IHe2 d hb); lia.
  - apply andb_true_iff in h as [ha hb]; specialize (IHe1 d ha); specialize (IHe2 d hb); lia.
  - apply andb_true_iff in h as [hab hc]; apply andb_true_iff in hab as [ha hb].
    specialize (IHe1 d ha); specialize (IHe2 d hb); specialize (IHe3 d hc); lia.
  - apply IHe; exact h.
Qed.
Lemma leaf_scoped : forall e d i ty, WScoped d e -> In (i,ty) (fvarLeaves e) ->
  i < d /\ WScoped i ty.
Proof.
  induction e; intros d i ty h hl; cbn [WScoped wscopedB fvarLeaves] in *; try contradiction.
  - apply andb_true_iff in h as [hi ht]; apply Nat.ltb_lt in hi.
    destruct hl as [he|hl]; [inversion he; subst; auto|].
    destruct (IHe n i ty ht hl); split; [lia|assumption].
  - apply andb_true_iff in h as [ha hb]; apply in_app_iff in hl; destruct hl; eauto.
  - apply andb_true_iff in h as [ha hb]; apply in_app_iff in hl; destruct hl; eauto.
  - apply andb_true_iff in h as [ha hb]; apply in_app_iff in hl; destruct hl; eauto.
  - apply andb_true_iff in h as [hab hc]; apply andb_true_iff in hab as [ha hb].
    repeat rewrite in_app_iff in hl; destruct hl as [hl|[hl|hl]]; eauto.
  - eauto.
Qed.
Lemma leaves_sub_refl : forall e, LeavesSub e e.
Proof. firstorder. Qed.
Lemma leaves_sub_trans : forall a b c, LeavesSub a b -> LeavesSub b c -> LeavesSub a c.
Proof. firstorder. Qed.
Lemma leaves_bounded_sub : forall e e', LeavesSub e' e -> LeavesBounded e -> LeavesBounded e'.
Proof. firstorder. Qed.
Lemma frame_fvar_type : forall d i ty, Frame d (EFVar i ty) -> Frame d ty /\ LeavesSub ty (EFVar i ty).
Proof.
  intros d i ty [hw [_ hl]]; cbn [WScoped wscopedB] in hw.
  apply andb_true_iff in hw as [hi ht]; apply Nat.ltb_lt in hi.
  assert (hs : LeavesSub ty (EFVar i ty)) by (intros l h; right; exact h).
  split; [|exact hs]; split; [exact (wscoped_mono ty i d ltac:(lia) ht)|split].
  - exact (hl (i,ty) (or_introl eq_refl)).
  - eapply leaves_bounded_sub; eauto.
Qed.
Lemma instantiate_leaves : forall e v k l,
  In l (fvarLeaves (instantiate1 e v k)) -> In l (fvarLeaves e) \/ In l (fvarLeaves v).
Proof.
  induction e; intros v k leaf h; cbn [instantiate1 fvarLeaves] in *; try tauto.
  - destruct (n =? k); [auto|destruct (k <? n); contradiction].
  - apply in_app_iff in h; destruct h as [h|h];
      [destruct (IHe1 v k leaf h)|destruct (IHe2 v k leaf h)];
      auto; left; apply in_app_iff; auto.
  - apply in_app_iff in h; destruct h as [h|h];
      [destruct (IHe1 v k leaf h)|destruct (IHe2 v (S k) leaf h)];
      auto; left; apply in_app_iff; auto.
  - apply in_app_iff in h; destruct h as [h|h];
      [destruct (IHe1 v k leaf h)|destruct (IHe2 v (S k) leaf h)];
      auto; left; apply in_app_iff; auto.
  - repeat rewrite in_app_iff in h; destruct h as [h|[h|h]];
      [destruct (IHe1 v k leaf h)|destruct (IHe2 v k leaf h)|destruct (IHe3 v (S k) leaf h)];
      auto; left; repeat rewrite in_app_iff; auto.
  - eauto.
Qed.
Lemma instantiate_wscoped : forall e v k d,
  WScoped d e -> WScoped d v -> WScoped d (instantiate1 e v k).
Proof.
  induction e; intros v k d he hv; cbn [WScoped wscopedB instantiate1] in *; try reflexivity; try exact he.
  - destruct (n =? k); [exact hv|destruct (k <? n); reflexivity].
  - apply andb_true_iff in he as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 v k d ha hv)|exact (IHe2 v k d hb hv)].
  - apply andb_true_iff in he as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 v k d ha hv)|exact (IHe2 v (S k) d hb hv)].
  - apply andb_true_iff in he as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 v k d ha hv)|exact (IHe2 v (S k) d hb hv)].
  - apply andb_true_iff in he as [hab hc]; apply andb_true_iff in hab as [ha hb].
    apply andb_true_iff; split; [apply andb_true_iff; split|].
    + exact (IHe1 v k d ha hv).
    + exact (IHe2 v k d hb hv).
    + exact (IHe3 v (S k) d hc hv).
  - exact (IHe v k d he hv).
Qed.
Lemma instantiate_bounded_leaves : forall e v k,
  LeavesBounded e -> LeavesBounded v -> LeavesBounded (instantiate1 e v k).
Proof.
  intros e v k he hv l h; destruct (instantiate_leaves e v k l h); auto.
Qed.
Theorem frame_instantiate : forall d body v,
  WScoped d body -> bvarBound body <= 1 -> LeavesBounded body -> Frame d v ->
  Frame d (instantiate1 body v 0).
Proof.
  intros d body v hw hb hl [hv [hvb hvl]]; split.
  - apply instantiate_wscoped; assumption.
  - split; [pose proof (bvarBound_instantiate1 body v 0 hvb hb); lia|].
    apply instantiate_bounded_leaves; assumption.
Qed.
Theorem frame_open : forall d A body,
  Frame d A -> WScoped d body -> bvarBound body <= 1 -> LeavesBounded body ->
  Frame (S d) (instantiate1 body (EFVar d A) 0).
Proof.
  intros d A body [hwA [hbA hlA]] hw hb hl.
  apply frame_instantiate; [exact (wscoped_mono body d (S d) ltac:(lia) hw)|exact hb|exact hl|].
  split.
  - cbn [WScoped wscopedB]; apply andb_true_iff; split; [apply Nat.ltb_lt; lia|exact hwA].
  - split; [reflexivity|intros [i ty] [he|h]; [inversion he; subst; exact hbA|apply hlA; exact h]].
Qed.
Theorem open_new_leaf : forall d A body i ty,
  WScoped d A -> WScoped d body ->
  In (i,ty) (fvarLeaves (instantiate1 body (EFVar d A) 0)) ->
  i=d -> ty=A.
Proof.
  intros d A body i ty hA hb hl hi.
  destruct (instantiate_leaves body (EFVar d A) 0 (i,ty) hl) as [he|he].
  - destruct (leaf_scoped body d i ty hb he); lia.
  - cbn [fvarLeaves] in he; destruct he as [he|he].
    + inversion he; reflexivity.
    + destruct (leaf_scoped A d i ty hA he); lia.
Qed.
Lemma abstract_leaves : forall e d k l, WScoped (S d) e ->
  In l (fvarLeaves (abstract1 e d k)) -> In l (fvarLeaves e) /\ fst l <> d.
Proof.
  induction e; intros d k leaf hw h; cbn [abstract1 fvarLeaves WScoped wscopedB] in *;
    try contradiction.
  - apply andb_true_iff in hw as [hi ht]; apply Nat.ltb_lt in hi.
    destruct (n =? d) eqn:hn; [contradiction|]; apply Nat.eqb_neq in hn.
    destruct h as [he|h].
    + subst leaf; split; [left; reflexivity|exact hn].
    + split; [right; exact h|].
      destruct leaf as [i ty]; destruct (leaf_scoped e n i ty ht h); cbn; lia.
  - apply andb_true_iff in hw as [ha hb]; apply in_app_iff in h.
    destruct h as [h|h]; [destruct (IHe1 d k leaf ha h)|destruct (IHe2 d k leaf hb h)];
      split; auto; apply in_app_iff; auto.
  - apply andb_true_iff in hw as [ha hb]; apply in_app_iff in h.
    destruct h as [h|h]; [destruct (IHe1 d k leaf ha h)|destruct (IHe2 d (S k) leaf hb h)];
      split; auto; apply in_app_iff; auto.
  - apply andb_true_iff in hw as [ha hb]; apply in_app_iff in h.
    destruct h as [h|h]; [destruct (IHe1 d k leaf ha h)|destruct (IHe2 d (S k) leaf hb h)];
      split; auto; apply in_app_iff; auto.
  - apply andb_true_iff in hw as [hab hc]; apply andb_true_iff in hab as [ha hb].
    repeat rewrite in_app_iff in h; destruct h as [h|[h|h]];
      [destruct (IHe1 d k leaf ha h)|destruct (IHe2 d k leaf hb h)|destruct (IHe3 d (S k) leaf hc h)];
      split; auto; repeat rewrite in_app_iff; auto.
  - exact (IHe d k leaf hw h).
Qed.
Lemma abstract_wscoped : forall e d k, WScoped (S d) e -> WScoped d (abstract1 e d k).
Proof.
  induction e; intros d k hw; cbn [WScoped wscopedB abstract1] in *; try reflexivity.
  - apply andb_true_iff in hw as [hi ht]; apply Nat.ltb_lt in hi.
    destruct (n =? d) eqn:hn; [reflexivity|]; apply Nat.eqb_neq in hn.
    apply andb_true_iff; split; [apply Nat.ltb_lt; lia|exact ht].
  - apply andb_true_iff in hw as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 d k ha)|exact (IHe2 d k hb)].
  - apply andb_true_iff in hw as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 d k ha)|exact (IHe2 d (S k) hb)].
  - apply andb_true_iff in hw as [ha hb]; apply andb_true_iff; split;
      [exact (IHe1 d k ha)|exact (IHe2 d (S k) hb)].
  - apply andb_true_iff in hw as [hab hc]; apply andb_true_iff in hab as [ha hb].
    apply andb_true_iff; split; [apply andb_true_iff; split|].
    + exact (IHe1 d k ha).
    + exact (IHe2 d k hb).
    + exact (IHe3 d (S k) hc).
  - exact (IHe d k hw).
Qed.
Lemma abstract_bound : forall e d k, bvarBound e <= k -> bvarBound (abstract1 e d k) <= S k.
Proof.
  induction e; intros d k hb; cbn [abstract1 bvarBound] in *; try lia.
  - destruct (n =? d); cbn; lia.
  - specialize (IHe1 d k); specialize (IHe2 d k); lia.
  - specialize (IHe1 d k); specialize (IHe2 d (S k)); lia.
  - specialize (IHe1 d k); specialize (IHe2 d (S k)); lia.
  - specialize (IHe1 d k); specialize (IHe2 d k); specialize (IHe3 d (S k)); lia.
  - exact (IHe d k hb).
Qed.
Theorem frame_inferred_pi : forall d A T,
  Frame d A -> Frame (S d) T -> Frame d (EForall A (abstract1 T d 0)).
Proof.
  intros d A T [ha [hba hla]] [ht [hbt hlt]]; split.
  - cbn [WScoped wscopedB]; apply andb_true_iff; split; [exact ha|apply abstract_wscoped; exact ht].
  - split.
    + cbn [bvarBound]; pose proof (abstract_bound T d 0 ltac:(lia)); lia.
    + intros leaf h; apply in_app_iff in h; destruct h as [h|h]; [apply hla; exact h|].
      apply hlt; exact (proj1 (abstract_leaves T d 0 leaf ht h)).
Qed.
Example fvar_direct_bound_is_separate :
  looseBVarsBounded 0 (EFVar 0 (EBVar 3)) = true.
Proof. reflexivity. Qed.
Example malformed_annotation_not_framed : ~ Frame 1 (EFVar 0 (EBVar 3)).
Proof. intros [_ [_ h]]; specialize (h (0,EBVar 3) (or_introl eq_refl)); discriminate. Qed.
End SourceFrame.
Print Assumptions SourceFrame.frame_open.
Print Assumptions SourceFrame.open_new_leaf.
Print Assumptions SourceFrame.frame_inferred_pi.
