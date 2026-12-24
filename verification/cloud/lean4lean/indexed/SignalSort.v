(** The choice of a bare parameter was inessential. Any unbounded
    level works, in any well-formed declarative theory. No numerical
    equations or product injectivity are required for the first test. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import ErasedRank Unbounded Spectrum Numerical
  StratChain StrengthClosed Overlap Universal Fragment SortPath
  SharedCNF Signal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

Theorem unbounded_test E U v : VEnvWF E -> vlevel_wf U v -> unbounded v ->
  (VHasType E U [] (VSort v) prop <-> collapsed E).
Proof.
  intros wf w un. split.
  - intro h. assert (hi : unbounded (VLSucc v)).
    { intro n. destruct (un n) as [xs p]. exists xs. cbn. lia. }
    refine (@unbounded_erases_all E U (VLSucc v) wf w hi _).
    intros W us _ ok G T x y valid ty a b.
    pose proof (@VHasType_instL E U W us [] _ _ ok h) as t.
    pose proof (@VIsDefEq_weak0 E W G _ _ _ (VEnvWF_closed wf) t) as g.
    pose proof (@sort_path E W G (vlevel_inst us v) prop wf valid g) as path.
    exact (VDF_proofIrrel (cast_apply path ty) a b).
  - intro c. apply (proj2 (c U [] _ _ _ I)). exact (conj w (conj w I)).
Qed.

Theorem sort_spectrum E U v : VEnvWF E -> numerical E -> vlevel_wf U v ->
  (VHasType E U [] (VSort v) prop <->
    match ceiling v with Some _ => True | None => collapsed E end).
Proof.
  intros wf num w. pose proof (ceiling_spec v) as s. destruct (ceiling v) as [n|].
  - split;[auto|intro].
    refine (@sort_prop E (S (S (S n))) wf (proj1 (numerical_exact wf) num _)
      ltac:(lia) U [] v I _ w).
    intro xs. now rewrite s.
  - exact (unbounded_test wf w s).
Qed.

Theorem bottom_spectrum E U v : VEnvWF E -> numerical E -> vlevel_wf U v ->
  (VHasType E U [] (VSort v) strat_bottom <->
    match ceiling v with Some _ => True | None => collapsed E end).
Proof.
  intros wf num w. rewrite <- (sort_spectrum wf num w).
  pose proof (proj1 (numerical_exact wf) num) as all.
  pose proof (@prop_self E U [] wf (all 3) I) as self.
  split;apply (prop_cast wf (all 1) (I : VCtxWF E U []));
    auto using strat_bottom_typed.
Qed.

Theorem every_level d f U v : scoped d f -> vlevel_wf U v ->
  (VHasType (model d f) U [] (VSort v) strat_bottom <->
    match ceiling v with Some _ => True | None => satisfiable f end).
Proof.
  intros sc w. rewrite (bottom_spectrum (VEnvDeclsWF_to_VEnvWF (proj1 (history sc)))
    (all_numbers sc) w).
  destruct (ceiling v); [reflexivity|exact (symbolic sc)].
Qed.

Print Assumptions unbounded_test.
Print Assumptions sort_spectrum.
Print Assumptions bottom_spectrum.
Print Assumptions every_level.
