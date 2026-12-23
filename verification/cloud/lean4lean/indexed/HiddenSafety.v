(** The enlarged target breaks product cancellation and type
    preservation while preserving the separation of sorts and
    product heads. The failure can be seen with no constants,
    universe parameters or extra reduction rules in the program. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratReduction RankTransfer
  Separation Spectrum ErasedRank Universal Unbounded SafeBeta Escape
  Arrows Reduction WeakHead Stuck Halting ProgramEscape HiddenDecl HiddenCollapse
  HiddenGraph HiddenTransfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section History.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (decl U v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (step w add).
Let upper := proj2 (transfer w add).

Theorem separation :
  RankUnique E /\ SortedSortInjectivity E /\ SortedHeadDisjoint E /\
  ~ at_number E 1 /\ ~ collapsed E.
Proof.
  split; [exact (proj1 (transfer w add))|]. split.
  - intros W G u r wg [l e]. exact (low_sort_inv upper wg (ex_intro _ _ e)).
  - split.
    + intros W G u A B wg [l e]. exact (low_sort_pi upper wg (ex_intro _ _ e)).
    + exact (conj (no_one add) (low_not_collapsed upper wf)).
Qed.

Theorem product_exact : SortedPiCancellation E <-> safe_target U v = true.
Proof.
  split.
  - intro cancel. destruct (safe_target U v) eqn:s; [reflexivity|].
    pose proof (@unsafe_props E U v w add s 0 [] _ _ I
      (@strat_prop_product E 0 [] _ _ _ (VLSucc VLZero) I
        (VHasType_sort E 0 [] VLZero I) (strat_bottom_typed E 0 _))
      (@strat_prop_product E 0 [] _ _ _ VLZero I
        (strat_bottom_typed E 0 []) (strat_bottom_typed E 0 _))) as probes.
    destruct (@strat_probe_of_pi E cancel 0 [] prop strat_bottom I probes) as [l eq].
    exfalso. exact (@low_sort_pi E upper 0 [] _ _ _ I (ex_intro _ _ eq)).
  - intro s. exact (proj1 (proj2 (proj1 (strat_injectivity_iff wf)
      (proj2 (injectivity_exact w add) s)))).
Qed.

Theorem preservation_exact :
  (ProbePreserves E <-> safe_target U v = true) /\
  (HeadPreserves E <-> safe_target U v = true) /\
  (ParallelSound E <-> safe_target U v = true).
Proof.
  destruct (safe_target U v) eqn:s.
  - pose proof (@safe_beta E wf (proj2 (injectivity_exact w add) s)) as ok.
    pose proof (@parallel_head E ok) as head. pose proof (head_probe head). tauto.
  - destruct (program_preservation wf (unsafe_programs w add s)) as [a [b c]].
    rewrite a,b,c. pose proof (low_not_collapsed upper wf). intuition discriminate.
Qed.

Theorem endpoint : untypable E stuck.
Proof.
  intro T. destruct separation as [unique [_ [apart _]]].
  exact (@sort_app_untyped E 0 [] VLZero prop T wf unique apart I).
Qed.

Theorem closed_failure : safe_target U v = false ->
  (forall P, VHasType E 0 [] P prop -> VHasType E 0 [] trigger P) /\
  (forall pat, VWHRed E 0 pat [] trigger stuck /\ VWHNF E 0 pat [] stuck) /\
  untypable E stuck.
Proof.
  intro s. split.
  - intros P p. pose proof (VHasType_sort E 0 [] VLZero I) as x.
    pose proof (VHasType_sort E 0 [] (VLSucc VLZero) I) as a.
    pose proof (@strat_prop_product E 0 [] _ _ _ (VLSucc (VLSucc VLZero)) I a
      (VIsDefEq_weak _ (VEnvWF_closed wf) p)) as fn.
    pose proof (VHasType_app (@unsafe_programs E U v w add s 0 [] dup _ I
      (conj (le_n 1) (le_n 1)) fn) x) as y. now rewrite vinst0_vlift in y.
  - split; [intro pat; split; [apply fire|apply stuck_normal]|exact endpoint].
Qed.
End History.

Print Assumptions separation.
Print Assumptions product_exact.
Print Assumptions preservation_exact.
Print Assumptions endpoint.
Print Assumptions closed_failure.
