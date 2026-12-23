(** Correspondence for the actual three singleton inputs, with arbitrary
    submitted recursors and arbitrary preceding declarations. Model the
    newly generated block, not the caller's proposed implementation. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Injectivity Spectrum GenericRank Universal SafeBeta
  Escape Unbounded LabelledProgram PropSelectors Singleton Prefix IndexedProject
  BlockWeakening SingletonCases SingletonStep.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition same_names env A :=
  forall n, find_decl n env = None <-> venv_constants A n = None.

Definition signature_at env A n :=
  match find_decl n env, venv_constants A n with
  | None, None => True
  | Some d, Some c => signature d = Some (Build_VConstVal c n)
  | _, _ => False
  end.

Definition introduced n := n = owner \/ n = maker \/ n = rec_name owner.

Definition lookups env A ds E :=
  forall n,
    (introduced n -> signature_at ds E n) /\
    (~ introduced n -> find_decl n ds = find_decl n env /\
                       venv_constants E n = venv_constants A n).

Lemma block_fresh env A s : same_names env A -> fresh_names env ->
  fresh_block A (output s).
Proof.
  intros both [b [c f]] cv mem.
  destruct s; (destruct mem as [<-|[<-|[<-|[]]]];
    [exact (proj1 (both _) b)|exact (proj1 (both _) c)|exact (proj1 (both _) f)]).
Qed.

Lemma update_lookups env A E s : fresh_block A (output s) ->
  venv_add_induct A (output s) = Some E ->
  lookups env A (block s ++ env) E /\
  (forall df, venv_defeqs E df <-> In df (vid_iotas (output s)) \/ venv_defeqs A df).
Proof.
  intro fresh.
  assert (b : venv_constants A owner = None).
  { destruct s; exact (fresh _ (or_introl eq_refl)). }
  assert (c : venv_constants A maker = None).
  { destruct s; exact (fresh _ (or_intror (or_introl eq_refl))). }
  assert (f : venv_constants A (rec_name owner) = None).
  { destruct s; exact (fresh _ (or_intror (or_intror (or_introl eq_refl)))). }
  destruct s; unfold venv_add_induct; cbn; unfold venv_add_const;
    unfold HiddenDecl.F, IndexedDecl.nameF, IndexedDecl.nameB, IndexedDecl.nameC;
    rewrite b; cbn; rewrite c; cbn; rewrite f;
    injection 1 as <-; (split; [|intro df; cbn; intuition congruence]).
  all: intro n; split.
  all: try solve [intros [->|[->| ->]]; reflexivity].
  all: intro old; unfold introduced in old;
    assert (hb : name_eqb n owner = false) by
      (destruct (name_eqb n owner) eqn:q; [apply name_eqb_eq in q; tauto|reflexivity]);
    assert (hc : name_eqb n maker = false) by
      (destruct (name_eqb n maker) eqn:q; [apply name_eqb_eq in q; tauto|reflexivity]);
    assert (hf : name_eqb n (rec_name owner) = false) by
      (destruct (name_eqb n (rec_name owner)) eqn:q; [apply name_eqb_eq in q; tauto|reflexivity]);
    cbn; rewrite hf,hc,hb; auto.
Qed.

Lemma lookups_preserve env A ds E :
  lookups env A ds E -> same_names env A ->
  same_names ds E /\
  ((forall n, signature_at env A n) -> forall n, signature_at ds E n).
Proof.
  intros upd old.
  assert (cases : forall n, introduced n \/ ~ introduced n).
  { intro n. unfold introduced.
    destruct (name_eqb n owner) eqn:a, (name_eqb n maker) eqn:b,
      (name_eqb n (rec_name owner)) eqn:c;
      try (left; apply name_eqb_eq in a; tauto);
      try (left; apply name_eqb_eq in b; tauto);
      try (left; apply name_eqb_eq in c; tauto).
    right. intros [->|[->| ->]]; rewrite name_eqb_refl in *; discriminate. }
  split.
  - intro n. destruct (cases n) as [new|other].
    + pose proof (proj1 (upd n) new) as ok. unfold signature_at in ok.
      destruct (find_decl n ds), (venv_constants E n); unfold same_names in *; intuition discriminate.
    + destruct (proj2 (upd n) other) as [x y]. rewrite x, y. apply old.
  - intros all n. destruct (cases n) as [new|other]; [exact (proj1 (upd n) new)|].
    destruct (proj2 (upd n) other) as [x y]. unfold signature_at. rewrite x, y. apply all.
Qed.

Definition sound E :=
  DefEqInjectivity E /\ ParallelSound E /\ ~ universal_programs E /\
  ~ labelled_programs E /\ ~ selectors E /\ ~ collapsed E /\
  (forall W v, vlevel_wf W v ->
    (equal_selectors E W v <-> vlevel_equiv v VLZero)).

Lemma sound_injective E : VEnvWF E -> DefEqInjectivity E -> sound E.
Proof.
  intros wf inj. pose proof (injection_excludes wf inj) as no.
  assert (one : ~ at_number E 1) by (intro h; exact (no (render_prop wf h))).
  split; [exact inj|]. split; [exact (@safe_beta E wf inj)|]. split; [exact no|].
  split; [intro h; exact (no (proj1 (labelled_iff_universal wf) h))|].
  split; [intro h; exact (no (selectors_program wf h))|].
  exact (conj (no_first_collapse wf one) (no_first_exact wf one)).
Qed.

(** The only cross-prefix hypothesis is agreement on absence of names.
    Reading old declaration types is optional. If that stronger invariant
    holds initially, it also holds afterwards by lookups_preserve. *)
Theorem bridge n env A trace s recs ds :
  VEnvDeclsWF trace A -> DefEqInjectivity A -> same_names env A ->
  admit_inductive n env [family s] [constructor_at s] recs = Accept ds ->
  exists E,
    ds = block s ++ env /\ project_block (firstn 3 ds) = Some (output s) /\
    venv_add_induct A (output s) = Some E /\
    VEnvDeclsWF (VDInduct (output s) :: trace) E /\
    lookups env A ds E /\ same_names ds E /\
    (forall df, venv_defeqs E df <-> In df (vid_iotas (output s)) \/ venv_defeqs A df) /\
    sound E.
Proof.
  intros hist inj names accept.
  destruct (Prefix.recursors_forced accept) as [fresh [_ ->]].
  pose proof (@block_fresh env A s names fresh) as f.
  assert (ord : venv_ordered venv_empty A) by (split;cbn;intros;[discriminate|contradiction]).
  destruct (exists_addInduct (proj1 (block_weakening ord (wf_generated s)) f)) as [E add].
  destruct (generated_step (VEnvDeclsWF_to_VEnvWF hist) inj add) as [step safe].
  pose proof (VEnvDeclsWF_decl step hist) as next.
  destruct (@update_lookups env A E s f add) as [look eq].
  exists E. split; [reflexivity|]. split; [exact (read_generated s)|].
  split; [exact add|]. split; [exact next|]. split; [exact look|].
  split; [exact (proj1 (lookups_preserve look names))|].
  exact (conj eq (sound_injective (VEnvDeclsWF_to_VEnvWF next) safe)).
Qed.

Corollary empty_bridge n s recs ds :
  admit_inductive n [] [family s] [constructor_at s] recs = Accept ds ->
  exists E, project_block ds = Some (output s) /\
    VEnvDeclsWF [VDInduct (output s)] E /\
    (forall n, signature_at ds E n) /\ sound E.
Proof.
  intro h. assert (names : same_names [] venv_empty) by (intro; split;reflexivity).
  destruct (bridge VEnvDeclsWF_empty empty_injectivity names h)
    as [E [eq [proj [_ [hist [look [_ [_ ok]]]]]]]].
  exists E. split; [rewrite eq, app_nil_r;apply read_generated|].
  split; [exact hist|]. split; [|exact ok].
  exact (proj2 (lookups_preserve look names) (fun n => I)).
Qed.

Print Assumptions block_fresh.
Print Assumptions update_lookups.
Print Assumptions lookups_preserve.
Print Assumptions sound_injective.
Print Assumptions bridge.
Print Assumptions empty_bridge.
