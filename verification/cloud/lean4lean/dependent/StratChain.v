(** Universe-changing conversion, without a stratified inversion hypothesis.

    A and B may be equal at one sort and B and C at another.
    Re-typing either equality at the other sort would require uniqueness.
    Instead take both equalities through the same contravariant predicate
    T ↦ (Π _:T, ⊥). Because impredicative products land in Prop, their
    images compose at literal Sort 0. One application of domain cancellation
    in Prop recovers A = C at some sort. No comparison of the two universe
    annotations, and no level-preserving assumption on conversion, is used. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition SortedEq (E : VEnv) (U : nat) (G : list VExpr) (A B : VExpr) :=
  exists u, VIsDefEq E U G A B (VSort u).

Definition SortedSortInjectivity (E : VEnv) : Prop :=
  forall U G u v, VCtxWF E U G ->
    SortedEq E U G (VSort u) (VSort v) -> vlevel_equiv u v.

Definition SortedPiCancellation (E : VEnv) : Prop :=
  forall U G A B A' B', VCtxWF E U G ->
    SortedEq E U G (VForallE A B) (VForallE A' B') ->
    SortedEq E U G A A' /\ SortedEq E U (A :: G) B B'.

Definition SortedHeadDisjoint (E : VEnv) : Prop :=
  forall U G u A B, VCtxWF E U G ->
    ~ SortedEq E U G (VSort u) (VForallE A B).

Definition strat_bottom := VForallE (VSort VLZero) (VBVar 0).
Definition strat_probe A := VForallE A strat_bottom.

Lemma strat_bottom_typed E U G :
  VHasType E U G strat_bottom (VSort VLZero).
Proof.
  eapply VDF_defeqDF with (A := VSort (VLIMax (VLSucc VLZero) VLZero)).
  - apply VDF_sortDF; [now split | exact I | intro; reflexivity].
  - apply VDF_forallEDF; [apply VHasType_sort; exact I |].
    apply VDF_bvar. exact (VLookupZero (VSort VLZero) G).
Qed.

Lemma strat_probe_map E U G A B :
  VEnvWF E -> VCtxWF E U G -> SortedEq E U G A B ->
  VIsDefEq E U G (strat_probe A) (strat_probe B) (VSort VLZero).
Proof.
  intros wf wg [u h].
  eapply VDF_defeqDF with (A := VSort (VLIMax u VLZero)).
  - apply VDF_sortDF; [split; [exact (VIsDefEq_sort_r wf wg h) | exact I]
                    |exact I |intro; reflexivity].
  - apply VDF_forallEDF; [exact h | apply strat_bottom_typed].
Qed.

Definition StratProbeCancellation (E : VEnv) : Prop :=
  forall U G A B, VCtxWF E U G ->
    VIsDefEq E U G (strat_probe A) (strat_probe B) (VSort VLZero) ->
    SortedEq E U G A B.

Lemma strat_probe_of_pi E : SortedPiCancellation E -> StratProbeCancellation E.
Proof.
  intros pi U G A B wg h.
  exact (proj1 (pi _ _ A strat_bottom B strat_bottom wg (ex_intro _ _ h))).
Qed.

Lemma sorted_sym E U G A B :
  SortedEq E U G A B -> SortedEq E U G B A.
Proof. intros [u h]; exists u; now apply VDF_symm. Qed.

Theorem strat_probe_trans E U G A B C :
  VEnvWF E -> StratProbeCancellation E -> VCtxWF E U G ->
  SortedEq E U G A B -> SortedEq E U G B C -> SortedEq E U G A C.
Proof.
  intros wf reflect wg h k.
  apply reflect; [exact wg |].
  eapply VDF_trans; [exact (strat_probe_map wf wg h) | exact (strat_probe_map wf wg k)].
Qed.

Lemma strat_cons E U G A u :
  VCtxWF E U G -> VHasType E U G A (VSort u) -> VCtxWF E U (A :: G).
Proof. intros wg h; split; [exact wg | now exists u]. Qed.

(** The following hypothesis is needed only at applications, with an
    argument already known to have both domain types. *)
Definition StratAppCoherence (E : VEnv) : Prop :=
  forall U G A B A' B' a, VCtxWF E U G ->
    SortedEq E U G (VForallE A B) (VForallE A' B') ->
    VHasType E U G a A -> VHasType E U G a A' ->
    SortedEq E U G (vinst0 B a) (vinst0 B' a).

Lemma strat_app_of_pi E :
  VEnvWF E -> SortedPiCancellation E -> StratAppCoherence E.
Proof.
  intros wf pi U G A B A' B' a wg h ha _.
  destruct (proj2 (pi _ _ _ _ _ _ wg h)) as [v k].
  exists v. exact (VIsDefEq_inst0 (VEnvWF_closed wf) k ha).
Qed.

Section Core.
  Context {E : VEnv} (wf : VEnvWF E) (probe : StratProbeCancellation E).
  Context (sorts : SortedSortInjectivity E) (app : StratAppCoherence E).

  (** Conversion on the right is peeled independently. The main induction
      can then follow the first typing derivation, even in the application
      case. No simultaneous recursion on typing heights is required. *)
  Lemma strat_from_core U G e T T' :
    VHasTypeStrong E U G e T' true -> VCtxWF E U G ->
    (forall R, VHasTypeStrong E U G e R false -> SortedEq E U G T R) ->
    SortedEq E U G T T'.
  Proof.
    remember true as b eqn:Hb.
    induction 1; try discriminate; intros wg core.
    - exact (core _ H).
    - eapply strat_probe_trans; [exact wf | exact probe | exact wg
        |exact (IHVHasTypeStrong3 eq_refl wg core) |].
      exists u; exact (VIsDefEqStrong_defeq H0).
  Qed.

  Theorem strat_unique_strong U G e T T' b :
    VHasTypeStrong E U G e T b -> VCtxWF E U G ->
    VHasTypeStrong E U G e T' b -> SortedEq E U G T T'.
  Proof.
    intros h. revert T'.
    induction h as
      [G i A u hl wu ha iha
      |G l l' wl wl' eq
      |G c ci ls u hc hls len wu hc0 ihc0 ht iht
      |G A B f a u v wu wv ha iha hb ihb hp ihp hf ihf hx ihx ht iht
      |G A B e u v wu wv ha iha hb ihb he ihe hp ihp
      |G A B u v wu wv ha iha hb ihb
      |G e A h ih
      |G e A B u wu eq ha iha hb ihb he ihe];
      intros T' wg k.
    - inversion k as [G' i' A' v hl' wv ha' | | | | | | |]; subst.
      rewrite (VLookup_deterministic hl hl').
      exists v. exact (VHasTypeStrong_hasType ha').
    - inversion k as [|G' l0 l2 w0 w2 eq2 | | | | | |]; subst.
      exists (VLSucc (VLSucc l')). apply VDF_sortDF; [exact wl' |exact w2 |].
      exact (vlevel_succ_congr (vlevel_equiv_trans (vlevel_equiv_symm eq) eq2)).
    - inversion k as [| |G' c' ci' ls' v hc' | | | | |]; subst.
      rewrite hc in hc'; inversion hc'; subst ci'.
      exists u. exact (VHasTypeStrong_hasType ht).
    - inversion k as [| | |G' A' B' f' a' u' v' wu' wv' ha' hb' hp' hf' hx' ht' | | | |]; subst.
      exact (@app _ _ _ _ _ _ _ wg (ihf _ wg hf')
        (VHasTypeStrong_hasType hx) (VHasTypeStrong_hasType hx')).
    - inversion k as [| | | |G' A' B' e' u' v' wu' wv' ha' hb' he' hp' | | |]; subst.
      pose proof (VHasTypeStrong_hasType ha) as hA.
      destruct (ihe _ (strat_cons wg hA) he') as [w hw].
      exists (VLIMax u w). exact (VDF_forallEDF hA hw).
    - inversion k as [| | | | |G' A' B' u' v' wu' wv' ha' hb' | |]; subst.
      pose proof (strat_cons wg (VHasTypeStrong_hasType ha)) as wg'.
      exists (VLSucc (VLIMax u v)).
      apply VDF_sortDF; [now split |now split |].
      apply vlevel_imax_congr.
      + exact (@sorts _ _ _ _ wg (iha _ wg ha')).
      + exact (@sorts _ _ _ _ wg' (ihb _ wg' hb')).
    - apply (strat_from_core k wg). intros R hR. exact (ih _ wg hR).
    - eapply strat_probe_trans; [exact wf |exact probe |exact wg
        | |exact (ihe _ wg k)].
      exists u. apply VDF_symm. exact (VIsDefEqStrong_defeq eq).
  Qed.
End Core.

Theorem strat_unique E U G e A B :
  VEnvWF E -> SortedSortInjectivity E -> SortedPiCancellation E ->
  VCtxWF E U G ->
  VHasType E U G e A -> VHasType E U G e B -> SortedEq E U G A B.
Proof.
  intros wf sorts pi wg ha hb.
  exact (strat_unique_strong wf (strat_probe_of_pi pi) sorts
    (strat_app_of_pi wf pi)
    (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg ha))) wg
    (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg hb)))).
Qed.

Theorem strat_retype E U G e e' A B :
  VEnvWF E -> SortedSortInjectivity E -> SortedPiCancellation E ->
  VCtxWF E U G ->
  VHasType E U G e A -> VIsDefEq E U G e e' B -> VIsDefEq E U G e e' A.
Proof.
  intros wf sorts pi wg typing h.
  destruct (strat_unique wf sorts pi wg (VIsDefEq_refl_l h) typing) as [u eq].
  exact (VDF_defeqDF eq h).
Qed.

Print Assumptions strat_probe_map.
Print Assumptions strat_probe_trans.
Print Assumptions strat_unique_strong.
Print Assumptions strat_unique.
Print Assumptions strat_retype.
