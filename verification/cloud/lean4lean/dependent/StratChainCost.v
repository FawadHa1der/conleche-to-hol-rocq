(** Length of the output telescope, not an execution-time bound.
    In the original erasure, a declaration with k slots introduces
    two predecessor occurrences per slot. Their next erasure appends
    2k slots. The packed version always needs a single slot here. *)
From Joint Require Export StratChainFamily.
Import ListNotations Repeated.
Set Implicit Arguments.
Unset Strict Implicit.

Module ChainCost.
Definition front i k G x y :=
  forall j, j <= i -> visible (label j) G x y =
    if Nat.eqb j i then repeat (@nil VLevel) k else [].

Definition slots (packed : bool) k := if packed then 1 else k.

Lemma packed_repetitions k : 0 < k -> pack (repeat (@nil VLevel) k) = [[]].
Proof.
  induction k as [|k ih]; [lia|]. intros _.
  cbn [repeat]. cbn [pack]. destruct k; [reflexivity|].
  now rewrite ih by lia.
Qed.

Lemma at_front i : front i 2 [] (atLevel i) (atLevel i).
Proof.
  intros j le. unfold visible, ctx_c_levels, atLevel.
  cbn [flat_map expr_c_levels]. destruct (Nat.eqb j i) eqn:e.
  - apply Nat.eqb_eq in e. subst. now rewrite name_eqb_refl.
  - destruct (name_eqb (label i) (label j)) eqn:h; [|reflexivity].
    apply name_eqb_eq, label_inj in h. apply Nat.eqb_neq in e. congruence.
Qed.

Definition step (packed : bool) i G x y :=
  if packed then packedConstant (entry i) 0 G x y else lowerConstant (entry i) 0 G x y.

Lemma step_shape {packed i k G x y D p q} :
  front i k G x y -> 0 < k -> step packed i G x y = Some (query D p q) ->
  exists f, D = erase_c_ctx (label i) f G ++ repeat (declared i) (slots packed k) /\
    p = erase_c (label i) f (length G) x /\ q = erase_c (label i) f (length G) y.
Proof.
  intros h pos. pose proof (h i (Nat.le_refl _)) as same. rewrite Nat.eqb_refl in same.
  assert (actual : forall m,
    ac_cbot (vcv_const (entry i)) (repeat [] m) = repeat (declared i) m).
  { intro m. unfold ac_cbot. rewrite map_repeat.
    destruct i; reflexivity. }
  unfold step, packedConstant, lowerConstant. cbn [entry vcv_name vcv_const].
  rewrite same. destruct (_ && _)%bool; destruct packed; intro low; try discriminate.
  - rewrite (packed_repetitions pos) in low. injection low as <- <- <-.
    exists (slot [[]]). split; [|now split]. unfold erase_at_ctx. destruct i; reflexivity.
  - injection low as <- <- <-. exists (slot (repeat [] k)). split; [|now split].
    unfold erase_at_ctx. cbn [entry vcv_const] in actual. now rewrite (actual k).
Qed.

Lemma step_length {packed i k G x y D p q} :
  front i k G x y -> 0 < k -> step packed i G x y = Some (query D p q) ->
  length D = length G + slots packed k.
Proof.
  intros h pos low. destruct (step_shape h pos low) as [f [-> _]].
  now rewrite length_app, erase_c_ctx_length, repeat_length.
Qed.

Lemma twice_occurs i j m :
  ctx_c_levels (label j) (repeat (twice i) m) =
    if Nat.eqb j i then repeat [] (2*m) else [].
Proof.
  induction m as [|m ih]; [destruct (Nat.eqb j i);reflexivity|].
  change (expr_c_levels (label j) (twice i) ++
    ctx_c_levels (label j) (repeat (twice i) m) = if Nat.eqb j i then repeat [] (2*S m) else []).
  rewrite ih. unfold twice, atLevel. cbn [expr_c_levels].
  destruct (Nat.eqb j i) eqn:e.
  - apply Nat.eqb_eq in e. subst. rewrite name_eqb_refl.
    replace (2*S m) with (S (S (2*m))) by lia. reflexivity.
  - destruct (name_eqb (label i) (label j)) eqn:h; [|reflexivity].
    apply name_eqb_eq, label_inj in h. apply Nat.eqb_neq in e. congruence.
Qed.

Lemma step_front {packed i k G x y D p q} :
  front (S i) k G x y -> 0 < k -> step packed (S i) G x y = Some (query D p q) ->
  front i (2 * slots packed k) D p q.
Proof.
  intros h pos low. destruct (step_shape h pos low) as [f [-> [-> ->]]].
  intros j le.
  assert (ne : label (S i) <> label j) by (intro eq; apply label_inj in eq; lia).
  pose proof (h j ltac:(lia)) as old. rewrite (proj2 (Nat.eqb_neq j (S i)) ltac:(lia)) in old.
  unfold visible in old. apply app_eq_nil in old as [cg cx].
  unfold visible. rewrite !erase_other by exact ne. rewrite cx, app_nil_r.
  unfold ctx_c_levels at 1. rewrite flat_map_app.
  change (ctx_c_levels (label j) (erase_c_ctx (label (S i)) f G) ++
    ctx_c_levels (label j) (repeat (twice i) (slots packed k)) = if Nat.eqb j i then repeat [] (2 * slots packed k) else []).
  rewrite erase_other_ctx by exact ne. rewrite cg. apply twice_occurs.
Qed.

Print Assumptions at_front.
Print Assumptions step_length.
Print Assumptions step_front.
End ChainCost.
