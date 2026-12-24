(** Pair the concrete history reader and the declarative replay function.
    Successful replay gives an exact account of signatures and equations.
    Well-formedness and admission are separate claims, proved for the
    generated fragment in PrefixMatchBridge. *)
From Stdlib Require Import List Sorting.Permutation.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import BlockWeakening SingletonBridge LimitGate
  PrefixMatchRead PrefixMatchReplay.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition rebuild env :=
  match scan env with Some tr => replay tr | None => None end.

Definition rules env := option_map (flat_map equations) (scan env).

(** No dropped, invented, or shadowed declarations. *)
Lemma inserted_unique A cs E : venv_add_const_vals A cs = Some E ->
  NoDup (map vcv_name cs).
Proof.
  revert A. induction cs as [|c cs ih]; intros A add; [constructor|].
  cbn [venv_add_const_vals] in add.
  destruct (venv_add_const A (vcv_name c) (vcv_const c)) as [B|] eqn:a; [|discriminate].
  constructor; [|exact (ih _ add)].
  intro inside. apply in_map_iff in inside as [d [eq mem]].
  pose proof (inserted_absent add mem) as h. rewrite eq in h.
  rewrite (venv_add_const_lookup_self _ _ _ a) in h. discriminate.
Qed.

Lemma replay_unique tr E : replay tr = Some E ->
  NoDup (map vcv_name (flat_map constants tr)).
Proof.
  revert E. induction tr as [|d tr ih]; intros E h; [constructor|].
  cbn [replay] in h. destruct (replay tr) as [A|] eqn:p; [|discriminate].
  unfold install in h.
  destruct (venv_add_const_vals A (constants d)) as [B|] eqn:add; [|discriminate].
  cbn [flat_map]. rewrite map_app.
  apply NoDup_app; [exact (inserted_unique add)|exact (ih A eq_refl)|].
  intros n. rewrite !in_map_iff. intros [x [<- hx]] [y [e hy]].
  pose proof (proj2 (proj1 (effects p) y) hy) as found.
  rewrite e, (inserted_absent add hx) in found. discriminate.
Qed.

Lemma signature_valid ds tr : scan ds = Some tr ->
  forall d, In d ds -> exists c, signature d = Some (Build_VConstVal c (decl_name d)).
Proof.
  intros ok d mem.
  pose proof (Permutation_in _ (scan_signs ok) (in_map signature _ _ mem)) as sig.
  rewrite in_map_iff in sig. destruct sig as [cv [h _]].
  unfold signature in *. destruct (CallReader.read _ _ _); [eexists; reflexivity|discriminate].
Qed.

Lemma name_order ds tr : scan ds = Some tr ->
  Permutation (map decl_name ds) (map vcv_name (flat_map constants tr)).
Proof.
  intro ok.
  set (key := fun v => match v with Some c => vcv_name c | None => NameAnon end).
  pose proof (Permutation_map key (scan_signs ok)) as h.
  rewrite !map_map in h. change (Permutation (map (fun d => key (signature d)) ds)
    (map vcv_name (flat_map constants tr))) in h.
  eapply Permutation_trans; [|exact h].
  apply Permutation_refl'. apply map_ext_in. intros d mem.
  destruct (signature_valid ok mem) as [c e]. rewrite e. reflexivity.
Qed.

Lemma reading ds tr E : scan ds = Some tr -> replay tr = Some E ->
  forall d, In d ds ->
    exists c, signature d = Some (Build_VConstVal c (decl_name d)) /\
              venv_constants E (decl_name d) = Some c.
Proof.
  intros ok rec d mem. destruct (signature_valid ok mem) as [c h]. exists c. split; [exact h|].
  pose proof (Permutation_in _ (scan_signs ok) (in_map signature _ _ mem)) as sig.
  rewrite h, in_map_iff in sig. destruct sig as [cv [q m]]. injection q as ->.
  exact (proj2 (proj1 (effects rec) _) m).
Qed.

Lemma name_domain ds tr E : scan ds = Some tr -> replay tr = Some E -> same_names ds E.
Proof.
  intros ok rec n.
  assert (gone : find_decl n ds = None <-> ~ In n (map decl_name ds)).
  { clear ok rec. induction ds as [|d ds ih]; cbn [find_decl map In]; [tauto|].
    destruct (name_eqb n (decl_name d)) eqn:which.
    - apply name_eqb_eq in which. intuition congruence.
    - assert (n <> decl_name d) by (intros ->; rewrite name_eqb_refl in which; discriminate).
      rewrite ih. intuition congruence. }
  rewrite gone.
  pose proof (name_order ok) as perm. split.
  - intro absent. destruct (venv_constants E n) as [c|] eqn:found; [|reflexivity].
    exfalso. apply absent. apply (Permutation_in _ (Permutation_sym perm)).
    exact (in_map vcv_name _ (Build_VConstVal c n)
      (proj1 (proj1 (effects rec) (Build_VConstVal c n)) found)).
  - intros absent m. pose proof (Permutation_in _ perm m) as inside.
    apply in_map_iff in inside as [cv [<- mem]].
    pose proof (proj2 (proj1 (effects rec) cv) mem). congruence.
Qed.

Definition signature_at ds E n :=
  match find_decl n ds, venv_constants E n with
  | None, None => True
  | Some d, Some c => signature d = Some (Build_VConstVal c n)
  | _, _ => False
  end.

Lemma lookup n ds d : find_decl n ds = Some d -> In d ds /\ n = decl_name d.
Proof.
  induction ds as [|x ds ih]; [discriminate|].
  cbn [find_decl In]. destruct (name_eqb n (decl_name x)) eqn:e.
  - apply name_eqb_eq in e. injection 1 as <-. tauto.
  - intro h. specialize (ih h). tauto.
Qed.

Theorem signatures ds tr E : scan ds = Some tr -> replay tr = Some E ->
  forall n, signature_at ds E n.
Proof.
  intros ok rec n. unfold signature_at. destruct (find_decl n ds) as [d|] eqn:h.
  - destruct (lookup h) as [mem ->]. destruct (reading ok rec mem) as [c [e g]].
    rewrite g. exact e.
  - rewrite (proj1 (name_domain ok rec n) h). exact I.
Qed.

Record corresponds ds E : Prop := {
  all_names : same_names ds E;
  no_shadow : NoDup (map decl_name ds);
  all_types : forall n, signature_at ds E n;
  all_rules : exists dfs, rules ds = Some dfs /\ forall df, venv_defeqs E df <-> In df dfs
}.

Theorem rebuild_exact ds E : rebuild ds = Some E -> corresponds ds E.
Proof.
  unfold rebuild. destruct (scan ds) as [tr|] eqn:ok; [|discriminate].
  intro rec. constructor.
  - exact (name_domain ok rec).
  - exact (Permutation_NoDup (Permutation_sym (name_order ok)) (replay_unique rec)).
  - exact (signatures ok rec).
  - exists (flat_map equations tr). unfold rules. rewrite ok.
    split; [reflexivity|exact (proj2 (effects rec))].
Qed.

Theorem from_history ds tr E :
  scan ds = Some tr -> VEnvDeclsWF tr E -> rebuild ds = Some E /\ corresponds ds E.
Proof.
  intros ok hist. assert (h : rebuild ds = Some E) by
    (unfold rebuild; rewrite ok; exact (reconstruct hist)).
  exact (conj h (rebuild_exact h)).
Qed.

Print Assumptions inserted_unique.
Print Assumptions replay_unique.
Print Assumptions signature_valid.
Print Assumptions name_order.
Print Assumptions reading.
Print Assumptions name_domain.
Print Assumptions lookup.
Print Assumptions signatures.
Print Assumptions rebuild_exact.
Print Assumptions from_history.
