(** Compile arbitrary labelled programs to executable LeanPort syntax.
    Reading commutes with both the term and the requested output type.
    The leaves can mention the surrounding context. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Universal WeakHead GenericProgram LabelledProgram
  CallReader StratChain StratGeneric PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition raise (p : nat -> expr) i := Syntax.lift 1 0 (p i).
Fixpoint etch (p : nat -> expr) (a : tree) :=
  match a with
  | leaf i => p i
  | arr b c => EPi NameAnon BDefault (etch p b) (Syntax.lift 1 0 (etch p c))
  end.
Fixpoint emit (p : nat -> expr) (t : tm tree) :=
  match t with
  | var i => EBVar i
  | lam a b => ELam NameAnon BDefault (etch p a) (emit (raise p) b)
  | app f x => EApp (emit p f) (emit p x)
  end.

Lemma lift_read ps e : forall d k x, d <= k -> read ps k e = Some x ->
  read ps (S k) (Syntax.lift 1 d e) = Some (vliftN 1 d x).
Proof.
  induction e; intros d k x le h; cbn [read Syntax.lift] in *; try discriminate.
  - destruct (Nat.ltb_spec n k); [|discriminate]. injection h as <-.
    cbn [read vliftN]. unfold vliftVar. rewrite (Nat.ltb_antisym d n).
    destruct (Nat.leb_spec d n);[rewrite (proj2 (Nat.ltb_lt (1+n) (S k)) ltac:(lia))|rewrite (proj2 (Nat.ltb_lt n (S k)) ltac:(lia))]; reflexivity.
  - destruct (vlevel_of_level ps l); inversion h. reflexivity.
  - destruct (arguments ps l); inversion h. reflexivity.
  - destruct (read ps k e1) as [a|] eqn:p, (read ps k e2) as [c|] eqn:q; try discriminate.
    injection h as <-. rewrite (IHe1 d k _ le p), (IHe2 d k _ le q). reflexivity.
  - destruct (read ps k e1) as [a|] eqn:p, (read ps (S k) e2) as [c|] eqn:q; try discriminate.
    injection h as <-. rewrite (IHe1 d k _ le p), (IHe2 (S d) _ _ (le_n_S _ _ le) q). reflexivity.
  - destruct (read ps k e1) as [a|] eqn:p, (read ps (S k) e2) as [c|] eqn:q; try discriminate.
    injection h as <-. rewrite (IHe1 d k _ le p), (IHe2 (S d) _ _ (le_n_S _ _ le) q). reflexivity.
Qed.

Definition reads ps k p q := forall i:nat, read ps k (p i) = Some (q i).
Lemma raise_reads ps k p q : reads ps k p q ->
  reads ps (S k) (raise p) (shift_leaves q).
Proof. intros h i. exact (@lift_read ps (p i) 0 k _ (Nat.le_0_l k) (h i)). Qed.

Lemma etch_read ps k p q a : reads ps k p q ->
  read ps k (etch p a) = Some (read_tree q a).
Proof.
  intro h. induction a; cbn [etch read read_tree]; [apply h|].
  rewrite IHa1, (@lift_read ps (etch p a2) 0 k _ (Nat.le_0_l k) IHa2). reflexivity.
Qed.

Theorem emit_read ps t : forall k p q, reads ps k p q ->
  Arrows.scoped k t -> read ps k (emit p t) = Some (labelled q t).
Proof.
  induction t; intros k p q h sc; cbn [read emit labelled].
  - rewrite (proj2 (Nat.ltb_lt _ _) sc). reflexivity.
  - rewrite (etch_read a h), (IHt (S k) _ _ (raise_reads h) sc). reflexivity.
  - rewrite (IHt1 k _ _ h (proj1 sc)), (IHt2 k _ _ h (proj2 sc)). reflexivity.
Qed.

Lemma read_supported ps e : forall k q, read ps k e = Some q ->
  forall env, core_supported env e = true.
Proof.
  induction e; intros k q h env; cbn [read] in h; cbn [core_supported];
    try discriminate; try reflexivity;
    destruct (read ps k e1) eqn:l; try discriminate.
  all: match type of h with context [read ?ps0 ?d ?e0] => destruct (read ps0 d e0) eqn:r end;
    try discriminate; now rewrite (IHe1 _ _ l env), (IHe2 _ _ r env).
Qed.

(** This judgment is on the declarative types of both reader outputs.
    It does not hypothesize acceptance of the input by executable infer. *)
Definition readable_programs E :=
  forall ps G n t p q T, VCtxWF E (length ps) G -> reads ps (length G) p q ->
  n <= length G -> proof_slots E (length ps) G n -> Arrows.scoped n t ->
  (forall i, VHasType E (length ps) G (q i) (VSort VLZero)) ->
  exists x A, read ps (length G) (emit p t) = Some x /\
    read ps (length G) (etch p T) = Some A /\ VHasType E (length ps) G x A.

Theorem readable_iff E : VEnvWF E -> (readable_programs E <-> identity_test E).
Proof.
  intro wf. split.
  - intro all.
    set (p := fun i => match i with
      | 0 => EPi NameAnon BDefault (ESort LZero) (EBVar 0)
      | S _ => EBVar 0 end).
    set (q := fun i => match i with 0 => strat_bottom | S _ => VBVar 0 end).
    assert (hq : forall i, VHasType E 0 [VSort VLZero] (q i) (VSort VLZero)).
    { intros [|i]; [apply strat_bottom_typed|apply VDF_bvar; vlk]. }
    specialize (all [] [VSort VLZero] 0 (lam (leaf 0) (var 0)) p q (leaf 1)
      (@strat_cons E 0 [] _ _ I (VHasType_sort E 0 [] VLZero I))
      ltac:(intros [|i];reflexivity)).

    destruct (all (Nat.le_0_l _) ltac:(intros i lt;lia) (le_n 1) hq) as (x & A & l & r & h).
    change (Some (VLam strat_bottom (VBVar 0)) = Some x) in l.
    change (Some (VBVar 0) = Some A) in r. injection l as <-. injection r as <-. exact h.
  - intros test ps G n t p q T wg rd le slots sc hp.
    assert (s : Arrows.scoped (length G) t).
    { clear -le sc. revert n le sc. generalize (length G). induction t; cbn; intros; [lia|eapply IHt; [|eassumption]; lia|firstorder]. }
    exists (labelled q t),(read_tree q T).
    split; [exact (emit_read rd s)|]. split; [exact (etch_read T rd)|].
    exact (proj2 (labelled_iff_identity wf) test _ _ _ _ _ _ wg slots sc hp).
Qed.

(** Ordinary substitution over executable expressions, including
    arbitrary annotations. No condition of closedness is needed. *)
Lemma commute e : forall k d, k <= d ->
  Syntax.lift 1 (S d) (Syntax.lift 1 k e) =
  Syntax.lift 1 k (Syntax.lift 1 d e).
Proof.
  induction e; intros k d h; cbn [Syntax.lift]; try reflexivity.
  { repeat match goal with |- context [ ?i <=? ?j ] => destruct (Nat.leb_spec i j) end;
      f_equal; lia.
  }
  all: f_equal; auto with arith.
Qed.

Lemma lift_add e : forall k j d, k <= j <= k + d ->
  Syntax.lift 1 j (Syntax.lift d k e) = Syntax.lift (S d) k e.
Proof.
  induction e; intros k j d h; cbn [Syntax.lift]; try reflexivity.
  { repeat match goal with |- context [ ?i <=? ?j ] => destruct (Nat.leb_spec i j) end;
      f_equal; lia.
  }
  all: f_equal; first [apply IHe1|apply IHe2|apply IHe3|apply IHe]; lia.
Qed.

Lemma drop_lift e : forall k d y,
  subst (k+d) y (Syntax.lift (S d) k e) = Syntax.lift d k e.
Proof.
  induction e; intros k d y; cbn [Syntax.lift subst]; try reflexivity.
  { destruct (Nat.leb_spec k n);
      repeat match goal with
      | |- context [ ?i =? ?j ] => destruct (Nat.eqb_spec i j)
      | |- context [ ?i <? ?j ] => destruct (Nat.ltb_spec i j)
      end; try lia; f_equal; lia.
  }
  all: f_equal; try first [apply IHe1|apply IHe2|apply IHe3|apply IHe].
  all: first [exact (IHe2 (S k) d y)|exact (IHe3 (S k) d y)].
Qed.

Lemma subst_raise e : forall k d y, k <= d ->
  subst (S d) y (Syntax.lift 1 k e) = Syntax.lift 1 k (subst d y e).
Proof.
  induction e; intros k d y h; cbn [Syntax.lift subst]; try reflexivity.
  { destruct (Nat.eq_dec n d) as [->|ne].
    + rewrite (proj2 (Nat.leb_le _ _) h), Nat.eqb_refl.
      replace (1+d) with (S d) by reflexivity. rewrite Nat.eqb_refl.
      replace (match d with 0 => y | S _ => Syntax.lift d 0 y end)
        with (Syntax.lift d 0 y) by (destruct d; [apply lift_zero|reflexivity]).
      symmetry. apply lift_add. lia.
    + repeat match goal with
      | |- context [ ?i <=? ?j ] => destruct (Nat.leb_spec i j)
      | |- context [ ?i =? ?j ] => destruct (Nat.eqb_spec i j)
      | |- context [ ?i <? ?j ] => destruct (Nat.ltb_spec i j)
      end; cbn [Syntax.lift]; try lia;
      repeat match goal with |- context [ ?i <=? ?j ] => destruct (Nat.leb_spec i j) end;
        f_equal; lia.
  }
  all: f_equal; first [apply IHe1|apply IHe2|apply IHe3|apply IHe]; lia.
Qed.

Lemma lift_etch a d p q :
  (forall i, q i = Syntax.lift 1 d (p i)) ->
  etch q a = Syntax.lift 1 d (etch p a).
Proof.
  intro h. induction a; cbn [etch Syntax.lift]; [apply h|].
  rewrite IHa1, IHa2, commute by lia. reflexivity.
Qed.

Lemma lift_emit t : forall d p q, (forall i, q i = Syntax.lift 1 d (p i)) ->
  emit q (Arrows.lift d t) = Syntax.lift 1 d (emit p t).
Proof.
  induction t; intros d p q h; cbn [emit Arrows.lift Syntax.lift].
  - destruct (d <=? i); reflexivity.
  - rewrite (lift_etch a h). f_equal. apply IHt.
    intro i. unfold raise. rewrite h, commute by lia. reflexivity.
  - now rewrite (IHt1 d p q h), (IHt2 d p q h).
Qed.

Lemma subst_etch a d p q y :
  (forall i, q i = subst d y (p i)) ->
  etch q a = subst d y (etch p a).
Proof.
  intro h. induction a; cbn [etch subst]; [apply h|].
  rewrite IHa1, IHa2, subst_raise by lia. reflexivity.
Qed.

Lemma subst_emit t : forall d p q x y,
  (forall i, q i = subst d y (p i)) -> emit q x = Syntax.lift d 0 y ->
  emit q (Arrows.sub d x t) = subst d y (emit p t).
Proof.
  induction t; intros d p q x y h e; cbn [emit Arrows.sub subst].
  - destruct (i =? d); [rewrite e; destruct d; [apply lift_zero|reflexivity]|reflexivity].
  - rewrite (subst_etch a h). f_equal. apply IHt.
    + intro i. unfold raise. rewrite h, subst_raise by lia. reflexivity.
    + rewrite (lift_emit x (d:=0) (p:=q) (q:=raise q) (fun _ => eq_refl)).
      rewrite e, lift_add by lia. reflexivity.
  - now rewrite (IHt1 d p q x y h e), (IHt2 d p q x y h e).
Qed.

Theorem emit_beta p b x :
  emit p (Arrows.sub 0 x b) = instantiate (emit (raise p) b) (emit p x).
Proof.
  apply subst_emit.
  - intro i. unfold raise. rewrite (drop_lift (p i) 0 0). symmetry. apply lift_zero.
  - now rewrite lift_zero.
Qed.

(** The executable contracts a prefix of lambdas in one operation.
    Adding one innermost argument to a pending substitution is exactly
    sequential beta with the outer arguments substituted first. *)
Lemma many_cons e : forall d x xs,
  subst_many d (x::xs) e = subst d x (subst_many (S d) xs e).
Proof.
  induction e; intros d x xs; cbn [subst_many]; try reflexivity.
  { destruct (Nat.ltb_spec n d) as [lt|ge].
    - rewrite (proj2 (Nat.ltb_lt n (S d)) ltac:(lia)). cbn [subst].
      rewrite (proj2 (Nat.eqb_neq n d) ltac:(lia)), (proj2 (Nat.ltb_ge d n) ltac:(lia)).
      reflexivity.
    - destruct (Nat.eq_dec n d) as [->|ne].
      + rewrite Nat.sub_diag, (proj2 (Nat.ltb_lt d (S d)) ltac:(lia)).
        cbn [subst nth_error]. now rewrite Nat.eqb_refl.
      + rewrite (proj2 (Nat.ltb_ge n (S d)) ltac:(lia)).
        replace (n-d) with (S (n-S d)) by lia. cbn [nth_error].
        destruct (nth_error xs (n-S d)) as [z|] eqn:l.
        * rewrite (drop_lift z 0 d). destruct d; [now rewrite lift_zero|reflexivity].
        * apply nth_error_None in l. cbn [subst length].
          rewrite (proj2 (Nat.eqb_neq (n-length xs) d) ltac:(lia)),
            (proj2 (Nat.ltb_lt d (n-length xs)) ltac:(lia)). f_equal. lia. }
  all: cbn [subst]; f_equal; auto.
Qed.

Inductive raw : expr -> expr -> Prop :=
| raw_root n bi A b x : raw (EApp (ELam n bi A b) x) (instantiate b x)
| raw_app f g x : raw f g -> raw (EApp f x) (EApp g x).

Lemma raw_emit p t u : labelled_wh t u -> raw (emit p t) (emit p u).
Proof.
  induction 1; cbn [emit]; [rewrite emit_beta; constructor|now constructor].
Qed.

Lemma raw_reflect p x y : raw x y ->
  forall t, x = emit p t -> exists u, labelled_wh t u /\ y = emit p u.
Proof.
  induction 1; intros [i|a c|l z] e; cbn [emit] in e; try discriminate.
  - destruct l; try discriminate. cbn [emit] in e. injection e; intros; subst.
    eexists. split; [apply labelled_head|symmetry;apply emit_beta].
  - injection e; intros; subst. destruct (IHraw l eq_refl) as [j [h ->]].
    exists (app j z). split; [now apply labelled_spine|reflexivity].
Qed.

Lemma raw_image p t y : VRTClosure raw (emit p t) y <->
  exists u, VRTClosure labelled_wh t u /\ y = emit p u.
Proof.
  split.
  - induction 1 as [|x z _ [v [r ->]] h].
    + exists t. split; [constructor|reflexivity].
    + destruct (raw_reflect (p:=p) h (t:=v) eq_refl) as [u [s eq]].
      exists u. split; [exact (VRTC_tail r s)|exact eq].
  - intros [u [r ->]]. induction r as [|v w _ ih h]; [constructor|].
    exact (VRTC_tail ih (raw_emit p h)).
Qed.

Lemma raw_normal p t :
  (forall y, ~ raw (emit p t) y) <-> (forall u, ~ wh_step (forget t) u).
Proof.
  split; intros norm y h.
  - destruct (forget_reflect h (t:=t) eq_refl) as [u [s _]]. exact (norm _ (raw_emit p s)).
  - destruct (raw_reflect (p:=p) h (t:=t) eq_refl) as [u [s _]]. exact (norm _ (forget_wh s)).
Qed.

Lemma raw_spine xs f g : raw f g -> raw (core_apps f xs) (core_apps g xs).
Proof.
  revert f g. induction xs as [|x xs ih]; intros f g h; [exact h|].
  apply ih. now apply raw_app.
Qed.

Lemma collect xs : forall head vs,
  VRTClosure raw (core_apps (subst_many 0 vs head) xs) (core_beta_collect head xs vs).
Proof.
  induction xs as [|x xs ih]; intros head vs.
  - destruct vs; [rewrite subst_many_nil|]; destruct head; exact VRTC_rfl.
  - destruct head; try (destruct vs; [rewrite subst_many_nil|]; exact VRTC_rfl).
    cbn [core_beta_collect subst_many]. unfold core_apps. cbn [fold_left].
    specialize (ih head2 (x::vs)). rewrite many_cons in ih.
    exact (VRTC_head (raw_spine xs (raw_root _ _ _ _ _)) ih).
Qed.

Theorem batch n bi A b x xs :
  exists z, raw (core_apps (ELam n bi A b) (x::xs)) z /\
    VRTClosure raw z (core_beta (ELam n bi A b) (x::xs)).
Proof.
  exists (core_apps (instantiate b x) xs).
  split; [exact (raw_spine xs (raw_root n bi A b x))|].
  pose proof (collect xs b [x]) as h. now rewrite subst_many_single in h.
Qed.

Print Assumptions lift_read.
Print Assumptions raise_reads.
Print Assumptions etch_read.
Print Assumptions emit_read.
Print Assumptions read_supported.
Print Assumptions readable_iff.
Print Assumptions commute.
Print Assumptions lift_add.
Print Assumptions drop_lift.
Print Assumptions subst_raise.
Print Assumptions lift_etch.
Print Assumptions lift_emit.
Print Assumptions subst_etch.
Print Assumptions subst_emit.
Print Assumptions emit_beta.
Print Assumptions many_cons.
Print Assumptions raw_emit.
Print Assumptions raw_reflect.
Print Assumptions raw_image.
Print Assumptions raw_normal.
Print Assumptions raw_spine.
Print Assumptions collect.
Print Assumptions batch.
