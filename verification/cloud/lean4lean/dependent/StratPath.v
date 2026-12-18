(** A transitive closure is sufficient as an intermediate equality.

    Each link is at a sort, but adjacent links may have different levels.
    If Π components can be recovered only up to such paths, first derive
    uniqueness up to a path, then retype along this path. Finally any
    path contracts to one judgmental equality by aligning the common
    endpoint of the two subpaths. No stratified injectivity is assumed. *)
From Stdlib Require Import List Relations.Relation_Operators.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import StratChain EquationsCodes EquationsEval.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition SortPath E U G := clos_trans _ (SortedEq E U G).

Definition PathPiCancellation E : Prop :=
  forall U G A B A' B', VCtxWF E U G ->
    SortPath E U G (VForallE A B) (VForallE A' B') ->
    SortPath E U G A A' /\ SortPath E U (A :: G) B B'.

Definition PathSortInjectivity E : Prop :=
  forall U G u v, VCtxWF E U G ->
    SortPath E U G (VSort u) (VSort v) -> vlevel_equiv u v.

Lemma strat_path_single E U G A B u :
  VIsDefEq E U G A B (VSort u) -> SortPath E U G A B.
Proof. intros h. apply t_step. now exists u. Qed.

Lemma strat_path_join E U G A B C :
  SortPath E U G A B -> SortPath E U G B C -> SortPath E U G A C.
Proof. intros h k. eapply t_trans; eassumption. Qed.

Lemma strat_path_sym E U G A B :
  SortPath E U G A B -> SortPath E U G B A.
Proof.
  intros h. induction h.
  - apply t_step; now apply sorted_sym.
  - exact (strat_path_join IHh2 IHh1).
Qed.

Lemma strat_path_inst E U G A B B' x :
  VEnvWF E -> SortPath E U (A :: G) B B' -> VHasType E U G x A ->
  SortPath E U G (vinst0 B x) (vinst0 B' x).
Proof.
  intros wf h hx. induction h.
  - destruct H as [v step]. exact (strat_path_single (u := v)
      (VIsDefEq_inst0 (VEnvWF_closed wf) step hx)).
  - exact (strat_path_join IHh1 IHh2).
Qed.

Lemma strat_path_lift E U G A B B' u :
  VHasType E U G A (VSort u) -> SortPath E U (A :: G) B B' ->
  SortPath E U G (VForallE A B) (VForallE A B').
Proof.
  intros ha h. induction h.
  - destruct H as [v step]. exact (strat_path_single (VDF_forallEDF ha step)).
  - exact (strat_path_join IHh1 IHh2).
Qed.

Lemma strat_path_strip E U G e T :
  VEnvWF E -> VHasTypeStrong E U G e T true -> VCtxWF E U G ->
  exists R, VHasTypeStrong E U G e R false /\ SortPath E U G R T.
Proof.
  intro wf. remember true as b eqn:hb. induction 1; try discriminate; intros wg.
  - exists A; split; [exact H |].
    destruct (VIsDefEq_isType wf wg (VHasTypeStrong_hasType H)) as [u ha].
    exact (strat_path_single ha).
  - destruct (IHVHasTypeStrong3 eq_refl wg) as [R [core path]].
    exists R; split; [exact core |].
    exact (strat_path_join path (strat_path_single (VIsDefEqStrong_defeq H0))).
Qed.

(** Structural induction on the expression. Peel conversions from
    both sides before comparing the syntax-directed judgments. *)
Theorem strat_path_unique_strong E U G e T T' :
  VEnvWF E -> PathSortInjectivity E -> PathPiCancellation E ->
  VCtxWF E U G -> VHasTypeStrong E U G e T true ->
  VHasTypeStrong E U G e T' true -> SortPath E U G T T'.
Proof.
  intros wf sorts pi. revert G T T'.
  induction e as [i|l|c ls|f ihf a iha|A iha b ihb|A iha B ihb];
    intros G T T' wg h k;
    destruct (strat_path_strip wf h wg) as [R [left L]];
    destruct (strat_path_strip wf k wg) as [R' [right Rpath]];
    refine (strat_path_join (strat_path_sym L) (strat_path_join _ Rpath)).
  - inversion left as [G1 i1 A u hl wu ha | | | | | | |]; subst.
    inversion right as [G2 i2 A' v hl' wv ha' | | | | | | |]; subst.
    rewrite (VLookup_deterministic hl hl').
    exact (strat_path_single (VHasTypeStrong_hasType ha')).
  - inversion left as [|G1 l1 v wl wv lv | | | | | |]; subst.
    inversion right as [|G2 l2 w wl' ww lw | | | | | |]; subst.
    apply strat_path_single with (u := VLSucc (VLSucc v)).
    apply VDF_sortDF; [exact wv |exact ww |].
    exact (vlevel_succ_congr (vlevel_equiv_trans (vlevel_equiv_symm lv) lw)).
  - inversion left as [| |G1 c1 ci ls1 u hc _ _ _ _ ht | | | | |]; subst.
    inversion right as [| |G2 c2 ci' ls2 u' hc' | | | | |]; subst.
    rewrite hc in hc'; inversion hc'; subst ci'.
    exact (strat_path_single (VHasTypeStrong_hasType ht)).
  - inversion left as [| | |G1 A B f1 a1 u v _ _ _ _ _ hf ha | | | |]; subst.
    inversion right as [| | |G2 A' B' f2 a2 u' v' _ _ _ _ _ hf' | | | |]; subst.
    destruct (pi _ _ _ _ _ _ wg (ihf _ _ _ wg hf hf')) as [_ body].
    exact (strat_path_inst wf body (VHasTypeStrong_hasType ha)).
  - inversion left as [| | | |G1 A1 B e1 u v _ _ ha _ hb | | |]; subst.
    inversion right as [| | | |G2 A2 B' e2 u' v' _ _ _ _ hb' | | |]; subst.
    pose proof (VHasTypeStrong_hasType ha) as hA.
    exact (strat_path_lift hA (ihb _ _ _ (strat_cons wg hA) hb hb')).
  - inversion left as [| | | | |G1 A1 B1 u v wu wv ha hb | |]; subst.
    inversion right as [| | | | |G2 A2 B2 u' v' wu' wv' ha' hb' | |]; subst.
    pose proof (strat_cons wg (VHasTypeStrong_hasType ha)) as wg'.
    apply strat_path_single with (u := VLSucc (VLIMax u v)).
    apply VDF_sortDF; [now split |now split |]. apply vlevel_imax_congr.
    + exact (sorts _ _ _ _ wg (iha _ _ _ wg ha ha')).
    + exact (sorts _ _ _ _ wg' (ihb _ _ _ wg' hb hb')).
Qed.

Lemma strat_path_convert E U G e e' A B :
  SortPath E U G A B -> VIsDefEq E U G e e' A -> VIsDefEq E U G e e' B.
Proof.
  intros h. induction h; intros eq.
  - destruct H as [u step]. exact (VDF_defeqDF step eq).
  - exact (IHh2 (IHh1 eq)).
Qed.

Theorem strat_path_contract E U G A B :
  VEnvWF E -> PathSortInjectivity E -> PathPiCancellation E ->
  VCtxWF E U G -> SortPath E U G A B -> SortedEq E U G A B.
Proof.
  intros wf sorts pi wg h. induction h.
  - exact H.
  - destruct IHh1 as [s left]. destruct IHh2 as [t right].
    pose proof (strat_path_unique_strong wf sorts pi wg
      (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg right)))
      (proj2 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg left)))) as path.
    exists s. exact (VDF_trans left (strat_path_convert path right)).
Qed.

Theorem strat_path_products E :
  VEnvWF E -> PathSortInjectivity E -> PathPiCancellation E -> SortedPiCancellation E.
Proof.
  intros wf sorts pi U G A B A' B' wg [w h].
  destruct (pi _ _ _ _ _ _ wg (strat_path_single h)) as [dom body].
  destruct (strat_path_contract wf sorts pi wg dom) as [s ha].
  split; [now exists s |].
  exact (strat_path_contract wf sorts pi (strat_cons wg (VIsDefEq_refl_l ha)) body).
Qed.

Theorem strat_path_empty_sorts {V : Type} (ST : SetTheory V) :
  PathSortInjectivity venv_empty.
Proof.
  intros U G u v wg h ls.
  destruct (@pointVal_exists V ST (fun _ _ => False) ls U G wg) as [rho hr].
  apply (@sortCode_injective V ST).
  change (pointEval (fun _ _ => False) ls rho (VSort u) =
          pointEval (fun _ _ => False) ls rho (VSort v)).
  induction h.
  - destruct H as [s eq]. exact (proj1 (pointEq_sound wg eq hr)).
  - exact (eq_trans IHh1 IHh2).
Qed.

Theorem strat_path_empty {V : Type} (ST : SetTheory V) :
  PathPiCancellation venv_empty -> SortedPiCancellation venv_empty.
Proof. exact (strat_path_products VEnvWF_empty (strat_path_empty_sorts ST)). Qed.

Print Assumptions strat_path_unique_strong.
Print Assumptions strat_path_contract.
Print Assumptions strat_path_products.
Print Assumptions strat_path_empty_sorts.
Print Assumptions strat_path_empty.
