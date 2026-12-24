(** Bare-constant unfolding cannot follow an alias cycle in a certified
    history. The measure counts declarations in the scanned history,
    not syntax nodes, levels, or the fuel of a conversion call. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchInst PrefixMatchAlias PrefixMatchStream PrefixMatchDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition keys tr := map vcv_name (flat_map constants tr).

Fixpoint birth (tr:list VDecl) n :=
  match tr with
  | [] => 0
  | _::old => if name_mem n (keys old) then birth old n else S (length old)
  end.

Lemma member n xs : name_mem n xs = true <-> In n xs.
Proof.
  unfold name_mem. rewrite existsb_exists. split.
  - intros [m [h eq]]. apply name_eqb_eq in eq. now subst.
  - intro h. exists n. split; [exact h|apply name_eqb_refl].
Qed.

Lemma born tr n : birth tr n <= length tr.
Proof.
  induction tr as [|d tr ih]; [reflexivity|].
  cbn [birth length]. destruct (name_mem n (keys tr)); lia.
Qed.

Lemma earlier d tr n : In n (keys tr) ->
  In n (keys (d::tr)) /\ birth (d::tr) n = birth tr n.
Proof.
  intro h. split.
  - unfold keys. cbn [flat_map]. rewrite map_app. apply in_or_app. now right.
  - cbn [birth]. now rewrite (proj2 (member _ _) h).
Qed.

Lemma key_iff tr E n : VEnvDeclsWF tr E ->
  (In n (keys tr) <-> exists c, venv_constants E n = Some c).
Proof.
  intro hist. pose proof (proj1 (effects (reconstruct hist))) as eq.
  unfold keys. rewrite in_map_iff. split.
  - intros [v [<- inside]]. exists (vcv_const v). now apply eq.
  - intros [c found]. exists (Build_VConstVal c n). split; [reflexivity|].
    apply eq. exact found.
Qed.

Lemma before tr A v m vs : VEnvDeclsWF tr A -> In (VDDef v) tr ->
  vdv_value v = VConst m vs ->
  In (vdv_name v) (keys tr) /\ In m (keys tr) /\ birth tr m < birth tr (vdv_name v).
Proof.
  intros hist. induction hist as [|E F d tr decl hist ih]; [contradiction|].
  intros [eq|old] body.
  - subst d. inversion decl as [|? ? ? wf add| | | | |]; subst.
    unfold VDefValWF in wf. rewrite body in wf.
    destruct (VHasType_const_inv (VEnvDeclsWF_to_VEnvWF hist) (I : VCtxWF E _ []) wf)
      as [c [found _]].
    pose proof (proj2 (key_iff m hist) (ex_intro _ c found)) as mem.
    assert (fresh : name_mem (vdv_name v) (keys tr) = false).
    { destruct (name_mem (vdv_name v) (keys tr)) eqn:f; [|reflexivity].
      apply member in f. apply (key_iff _ hist) in f as [z h].
      unfold venv_add_const in add. now rewrite h in add. }
    destruct (earlier (VDDef v) mem) as [more e].
    split; [left;reflexivity|]. split; [exact more|].
    rewrite e. cbn [birth]. rewrite fresh. exact ((proj2 (Nat.lt_succ_r _ _)) (born tr m)).
  - destruct (ih old body) as [x [y lt]].
    destruct (earlier d x) as [a p], (earlier d y) as [b q].
    rewrite p,q. auto.
Qed.

Definition height tr x :=
  match x with EConst n _ => birth tr n | _ => 0 end.

Definition advance ds ps e :=
  match e with
  | EConst _ _ => match core_unfold ds ps e with Accept x => x | _ => None end
  | _ => None
  end.

Theorem drops ds tr A ps e x : chunks ds -> certified ds tr A ->
  advance ds ps e = Some x -> height tr x < height tr e.
Proof.
  intros formed state. destruct e; try discriminate.
  cbn [advance]. destruct (core_unfold ds ps (EConst n l)) as [y| |] eqn:h;
    try discriminate. intros ->.
  destruct (raw_delta h) as (d & body & ok & clear_d & val & ->).
  apply get_iff in ok as [find _]. destruct (lookup find) as [mem ->].
  destruct (transparent_rule formed clear_d (parsed state) mem) as [v [r stored]].
  destruct (concrete_body r) as (t & X & T & b & ex & tt' & ->).
  rewrite val in b. injection b as <-.
  assert (pos : 0 < birth tr (decl_name d)).
  { assert (inside : In (decl_name d) (keys tr)).
    { unfold keys. apply in_map_iff. exists (vdv_const (semantic (decl_name d)
        (length (decl_params d)) T X)).
      split; [reflexivity|]. apply in_flat_map. eexists. split; [exact stored|now left]. }
    clear -inside. induction tr as [|a tr ih]; [contradiction|].
    cbn [birth]. destruct (name_mem (decl_name d) (keys tr)) eqn:f;
      [apply ih; now apply member|lia]. }
  rewrite instantiate_levels_correct.
  destruct body; try exact pos. cbn [read] in ex.
  destruct (arguments (decl_params d) l0) as [vs|]; [|discriminate].
  injection ex as <-.
  exact (proj2 (proj2 (@before tr A _ n vs (history state) stored eq_refl))).
Qed.

Fixpoint walk k ds ps e :=
  match k with
  | 0 => e
  | S i =>
    match advance ds ps e with
    | None => e
    | Some x => walk i ds ps x
    end
  end.

Lemma enough ds tr A ps : chunks ds -> certified ds tr A ->
  forall k e, height tr e <= k -> advance ds ps (walk k ds ps e) = None.
Proof.
  intros formed state. induction k as [|k ih]; intros e bound; cbn [walk].
  - destruct (advance ds ps e) eqn:h; [pose proof (drops formed state h); lia|reflexivity].
  - destruct (advance ds ps e) as [x|] eqn:h; [|exact h].
    apply ih. pose proof (drops formed state h). lia.
Qed.

Lemma output_length ds : chunks ds ->
  forall tr, scan ds = Some tr -> length tr <= length ds.
Proof.
  induction 1 as [|f ds _ ih|ds s n ps ty e _ ih]; intros tr h.
  - injection h as <-. reflexivity.
  - rewrite block_read in h. destruct (scan ds) as [ts|]; [|discriminate].
    injection h as <-. rewrite length_app. specialize (ih _ eq_refl).
    destruct f as [[]|]; cbn [length issued Singleton.block LimitGate.block]; lia.
  - assert (width (entry s n ps ty e) = plain) as sz by (destruct s; reflexivity).
    cbn [scan] in h. rewrite sz in h.
    destruct (read_plain (entry s n ps ty e)), (scan ds); try discriminate.
    injection h as <-. exact (le_n_S _ _ (ih _ eq_refl)).
Qed.

(** Measured directly in the concrete list. This stops when the result
    is no longer an unfoldable bare constant. It is not a WHNF claim. *)
Theorem endpoint ds tr A ps e : chunks ds -> certified ds tr A ->
  advance ds ps (walk (length ds) ds ps e) = None.
Proof.
  intros formed state. apply (enough ps formed state).
  eapply Nat.le_trans; [|exact (output_length formed (parsed state))].
  destruct e; try apply Nat.le_0_l. apply born.
Qed.

Print Assumptions member.
Print Assumptions born.
Print Assumptions earlier.
Print Assumptions key_iff.
Print Assumptions before.
Print Assumptions drops.
Print Assumptions enough.
Print Assumptions output_length.
Print Assumptions endpoint.
