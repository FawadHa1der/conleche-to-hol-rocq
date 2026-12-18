(** Recover the pinned DefEqInjectivity record, including its two independent
    input depths. The first three conditions below inspect only equalities
    at sorts. The fourth condition is exactly the reverse implication of
    the original weakening field. *)
From Stdlib Require Import List PeanoNat.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition StratReverseWeakening (E : VEnv) : Prop :=
  forall U n k G G' e1 e2, VCtxWF E U G' -> VCtxLiftN n k G G' ->
    VIsDefEqU E U G' (vliftN n k e1) (vliftN n k e2) ->
    VIsDefEqU E U G e1 e2.

(** A core product always leaves one unit of depth for either component,
    even when the outer typing derivation ends in several conversions. *)
Lemma strat_pi_depth E U G A B T n :
  VHasTypeStratified E U G (VForallE A B) T true n ->
  exists u v k, n = S k /\
    VHasTypeStratified E U G A (VSort u) true k /\
    VHasTypeStratified E U (A :: G) B (VSort v) true k.
Proof.
  intros h. destruct (VHasTypeStratified_to_core h) as [R core].
  inversion core as [| | | | |G0 A0 B0 u v k wu wv ha hb | |]; subst.
  exists u, v, k. auto.
Qed.

(** Re-labeling the sort consumes exactly that unit. *)
Lemma strat_change_level E U G B v' v k :
  vlevel_wf U v' -> vlevel_wf U v -> vlevel_equiv v' v ->
  VHasTypeStratified E U G B (VSort v') true k ->
  VHasTypeStratified E U G B (VSort v) true (S k).
Proof.
  intros wv' wv eq hb.
  eapply VHTSt_defeq with (A := VSort v') (u := VLSucc v').
  - exact wv'.
  - now apply VDF_sortDF.
  - apply VHTSt_base, VHTSt_sort'; [exact wv' |exact wv' |apply vlevel_equiv_refl].
  - apply VHTSt_base, VHTSt_sort'; [exact wv |exact wv' |now apply vlevel_equiv_symm].
  - exact hb.
Qed.

Section Recover.
  Context {E : VEnv} (wf : VEnvWF E).
  Context (sorts : SortedSortInjectivity E) (pi : SortedPiCancellation E).

  Lemma strat_cast_sort U G u e :
    VCtxWF E U G -> VIsDefEqU E U G (VSort u) e ->
    SortedEq E U G (VSort u) e.
  Proof.
    intros wg [T h]. exists (VLSucc u).
    exact (strat_retype wf sorts pi wg (VHasType_sort E U G u (VIsDefEq_sort_inv_l h)) h).
  Qed.

  Lemma strat_cast_pi U G A B e :
    VCtxWF E U G -> VIsDefEqU E U G (VForallE A B) e ->
    SortedEq E U G (VForallE A B) e.
  Proof.
    intros wg [T h].
    destruct (VHasType_forallE_inv wf (VIsDefEq_refl_l h)) as [[u ha] [v hb]].
    exists (VLIMax u v).
    exact (strat_retype wf sorts pi wg (VHasType_forallE ha hb) h).
  Qed.

  Theorem strat_pi_inversion U G A B A' B' V V' n n' :
    VCtxWF E U G ->
    VIsDefEqU E U G (VForallE A B) (VForallE A' B') ->
    VHasTypeStratified E U G (VForallE A B) V true n ->
    VHasTypeStratified E U G (VForallE A' B') V' true n' ->
    (exists u, VIsDefEq E U G A A' (VSort u) /\
       VHasTypeStratified E U G A (VSort u) true n) /\
    (exists v, VIsDefEq E U (A :: G) B B' (VSort v) /\
       VHasTypeStratified E U (A :: G) B (VSort v) true n /\
       VHasTypeStratified E U (A' :: G) B' (VSort v) true n').
  Proof.
    intros wg h ht ht'.
    destruct (@pi _ _ _ _ _ _ wg (strat_cast_pi wg h)) as [[s dom] [t body]].
    destruct (strat_pi_depth ht) as [u [v [k [-> [ha hb]]]]].
    destruct (strat_pi_depth ht') as [u' [v' [k' [-> [ha' hb']]]]].
    pose proof (VHasTypeStratified_hasType ha) as hA.
    pose proof (VHasTypeStratified_hasType ha') as hA'.
    pose proof (VHasTypeStratified_hasType hb) as hB.
    pose proof (VHasTypeStratified_hasType hb') as hB'.
    pose proof (strat_cons wg hA) as wga.
    pose proof (strat_cons wg hA') as wga'.
    split.
    - exists u. split; [exact (strat_retype wf sorts pi wg hA dom) |].
      exact (VHasTypeStratified_mono (Nat.le_succ_diag_r _) ha).
    - pose proof (strat_retype wf sorts pi wga hB body) as same.
      exists v. split; [exact same |]. split.
      + exact (VHasTypeStratified_mono (Nat.le_succ_diag_r _) hb).
      + pose proof (VIsDefEq_defeqDF_l (VEnvWF_closed wf) dom same) as shifted.
        pose proof (strat_unique wf sorts pi wga' hB' (VIsDefEq_refl_r shifted)) as levels.
        exact (strat_change_level (VIsDefEq_sort_r wf wga' hB')
          (VIsDefEq_sort_r wf wga hB) (@sorts _ _ _ _ wga' levels) hb').
  Qed.

  Theorem strat_build_injectivity :
    SortedHeadDisjoint E -> StratReverseWeakening E -> DefEqInjectivity E.
  Proof.
    intros apart reverse. constructor.
    - intros U G u v wg h. exact (@sorts _ _ _ _ wg (strat_cast_sort wg h)).
    - intros U G A B A' B' V V' n n' wg h ht ht'.
      exact (strat_pi_inversion wg h ht ht').
    - intros U G u A B wg h. exact (@apart _ _ _ _ _ wg (strat_cast_sort wg h)).
    - intros U n k G G' e1 e2 wg' lift. split.
      + exact (@reverse _ _ _ _ _ _ _ wg' lift).
      + intros [T h]. exists (vliftN n k T).
        exact (VIsDefEq_weakN (VEnvWF_closed wf) h lift).
  Qed.
End Recover.

Theorem strat_injectivity_iff E :
  VEnvWF E ->
  (DefEqInjectivity E <->
    SortedSortInjectivity E /\ SortedPiCancellation E /\
    SortedHeadDisjoint E /\ StratReverseWeakening E).
Proof.
  intros wf. split.
  - intros inj. split.
    + intros U G u v wg [w h]. exact (defeq_sort_inv inj wg (ex_intro _ _ h)).
    + split.
      * intros U G A B A' B' wg [w h].
        exact (VIsDefEqU_forallE_inv wf inj wg (ex_intro _ _ h)).
      * split.
        -- intros U G u A B wg [w h]. exact (defeq_sort_forallE_inv inj wg (ex_intro _ _ h)).
        -- intros U n k G G' e1 e2 wg' lift.
           exact (proj1 (defeq_weakN_iff inj (e1 := e1) (e2 := e2) wg' lift)).
  - intros [sorts [pi [apart reverse]]].
    exact (strat_build_injectivity wf sorts pi apart reverse).
Qed.

Print Assumptions strat_pi_depth.
Print Assumptions strat_change_level.
Print Assumptions strat_pi_inversion.
Print Assumptions strat_build_injectivity.
Print Assumptions strat_injectivity_iff.
