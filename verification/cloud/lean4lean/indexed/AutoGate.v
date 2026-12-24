(** Infer the largest passivity filter. The syntax gate only checks
    definitions reachable through selected names. Prune a name when any
    declaration of that name violates the current filter. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import RunHeadReflect RunHeadGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition subset (p q:name -> bool) := forall n, p n = true -> q n = true.
Definition good p d :=
  match decl_kind_of d with
  | DRecursor _ | DQuotient _ => false
  | DDefinition | DTheorem | DPrimitive _ =>
      match decl_value d with Some b => covered p b | None => false end
  | _ => true
  end.
Definition next ds p n :=
  forallb (fun d => if name_eqb n (decl_name d) then good p d else true) ds.
Fixpoint prune ds k :=
  match k with 0 => fun _ => true | S j => next ds (prune ds j) end.
Definition maximal ds := prune ds (length ds).

Lemma grow p q : subset p q -> forall e, covered p e = true -> covered q e = true.
Proof.
  intros h e. induction e;cbn [covered];auto.
  rewrite !andb_true_iff. tauto.
Qed.

Lemma step p q ds : subset p q -> subset (next ds p) (next ds q).
Proof.
  intros le n. unfold next. rewrite !forallb_forall. intros h d m.
  specialize (h d m). destruct (name_eqb _ _);[|reflexivity].
  unfold good in *. destruct (decl_kind_of d);try exact h;
    destruct (decl_value d);try discriminate;now apply (grow le).
Qed.

Lemma allowed ds p : forallb (check_entry p) ds = true <-> subset p (next ds p).
Proof.
  unfold subset,next. rewrite forallb_forall. split.
  - intros all n a. apply forallb_forall. intros d m.
    destruct (name_eqb n (decl_name d)) eqn:e;[|reflexivity].
    apply name_eqb_eq in e. subst n. specialize (all d m). unfold check_entry in all.
    rewrite a in all. exact all.
  - intros h d m. unfold check_entry. destruct (p (decl_name d)) eqn:a; [|reflexivity].
    specialize (h _ a). rewrite forallb_forall in h. specialize (h d m).
    rewrite name_eqb_refl in h. exact h.
Qed.

Lemma descends ds k : subset (prune ds (S k)) (prune ds k).
Proof. induction k; [intros n h;reflexivity|now apply step]. Qed.

Lemma contains ds p k :
  forallb (check_entry p) ds = true -> subset p (prune ds k).
Proof.
  intro h. induction k;[intros n a;reflexivity|].
  intros n a. exact (@step _ _ ds IHk n (proj1 (@allowed ds p) h n a)).
Qed.

Definition left_count ds p := length (filter (fun d => p (decl_name d)) ds).

Lemma smaller ds p q : subset q p ->
  (exists d, In d ds /\ p (decl_name d) = true /\ q (decl_name d) = false) ->
  left_count ds q < left_count ds p.
Proof.
  intro le. unfold left_count.
  induction ds as [|a ds ih];intros [d [m [h z]]];[contradiction|].
  assert (bound : left_count ds q <= left_count ds p).
  { clear ih m. unfold left_count. induction ds;[reflexivity|].
    cbn [filter]. destruct (q (decl_name a0)) eqn:e;[rewrite (le _ e)|destruct (p (decl_name a0))];cbn [length];lia. }
  unfold left_count in bound. cbn [filter]. destruct m as [<-|m].
  - rewrite h,z. cbn [length]. lia.
  - specialize (ih (ex_intro _ d (conj m (conj h z)))).
    destruct (q (decl_name a)) eqn:e;[rewrite (le _ e)|destruct (p (decl_name a))];cbn [length];lia.
Qed.

Lemma exhausted ds k : forallb (check_entry (prune ds k)) ds = false ->
  k + left_count ds (prune ds k) <= length ds.
Proof.
  induction k as [|k ih];intro fail.
  - unfold left_count. cbn [prune]. rewrite filter_true. lia.
  - assert (bad : forallb (check_entry (prune ds k)) ds = false).
    { destruct (forallb _ _) eqn:p;[|reflexivity].
      pose proof (proj1 (allowed _ _) p) as le.
      assert (ok : forallb (check_entry (prune ds (S k))) ds = true)
        by (apply allowed;apply step;exact le).
      congruence. }
    specialize (ih bad).
    assert (decrease : left_count ds (prune ds (S k)) < left_count ds (prune ds k)).
    { apply smaller;[apply descends|].
      apply not_true_iff_false in bad.
      destruct (find (fun d => negb (check_entry (prune ds k) d)) ds) as [d|] eqn:f.
      - apply find_some in f as [m f]. apply negb_true_iff in f.
        unfold check_entry in f. destruct (prune ds k (decl_name d)) eqn:hit;try discriminate.
        exists d. split;[exact m|]. split;[exact hit|]. apply not_true_iff_false.
        cbn [prune]. unfold next. rewrite forallb_forall. intro h.
        specialize (h d m). rewrite name_eqb_refl in h. unfold good in h. congruence.
      - exfalso. apply bad,forallb_forall. intros d m.
        apply negb_false_iff. exact (find_none _ _ f d m). }
    lia.
Qed.

Theorem stable ds : forallb (check_entry (maximal ds)) ds = true.
Proof.
  unfold maximal. destruct (forallb _ _) eqn:h;[reflexivity|].
  pose proof (@exhausted _ _ h) as p.
  exfalso. apply not_true_iff_false in h. apply h.
  apply forallb_forall. intros d m. unfold check_entry.
  destruct (prune ds (length ds) (decl_name d)) eqn:e;[|reflexivity].
  assert (t : In d (filter (fun x => prune ds (length ds) (decl_name x)) ds))
    by (apply filter_In;auto).
  unfold left_count in p. destruct (filter _ ds);[contradiction|cbn [length] in p;lia].
Qed.

Theorem optimal ds e : covered (maximal ds) e = true <->
  exists p, gate p ds e = true.
Proof.
  split.
  - intro h. exists (maximal ds). unfold gate. now rewrite h,stable.
  - intros [p h]. apply andb_true_iff in h as [c all].
    exact (grow (@contains ds p (length ds) all) c).
Qed.

Theorem automatic ds ps e : covered (maximal ds) e = true -> passive ds ps e.
Proof.
  intro h. apply (gate_passive (allow:=maximal ds)). unfold gate. now rewrite h,stable.
Qed.

Print Assumptions grow.
Print Assumptions step.
Print Assumptions allowed.
Print Assumptions descends.
Print Assumptions contains.
Print Assumptions smaller.
Print Assumptions exhausted.
Print Assumptions stable.
Print Assumptions optimal.
Print Assumptions automatic.
