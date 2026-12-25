(** Two term-closed tests, one universe variable. Typing the beta
    redex at bottom detects universal computation over propositions.
    Typing its reduct at bottom detects full collapse. Typability of
    the same generic sort applied to itself is a second collapse test. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows StratChain StratClosed ErasedRank Spectrum
  Elimination EliminationWitness Pullback Universal LabelledProgram
  Unbounded SparseHistory SparseSpectrum Escape SafeBeta.
From Grove Require Import SelectorPull SelectorSort.
From Canopy Require Choice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition self := VApp generic generic.
Definition redex F := VHasType F 1 [] (wrap generic) strat_bottom.
Definition reduct F := VHasType F 1 [] generic strat_bottom.
Definition closed_arrows F :=
  forall U t p T, Arrows.scoped 0 t ->
    (forall i,VHasType F U [] (p i) (VSort VLZero)) ->
    VHasType F U [] (labelled p t) (read_tree p T).

Lemma safe_redex E F : VEnvWF E -> DefEqInjectivity E -> Pull F E -> ~redex F.
Proof.
  intros wf inj back ty.
  destruct (@back 1 [] _ _ _ I ty) as (f&K&cm&wk&h).
  cbn [cm_ctx List.app] in wk,h.
  unfold wrap,generic,witness,strat_bottom in h.
  rewrite !(cm_app cm),!(cm_lam cm),!(cm_pi cm),!(cm_sort cm),!(cm_bvar cm) in h.
  pose proof (@parallel_head E (@safe_beta E wf inj) 1 K _ _ _ wk
    (unwrap E 1 vpat_empty K generic) h) as beta.
  pose proof (VHasType_sort E 1 K (VLParam 0) (Nat.lt_0_succ 0)) as direct.
  destruct (@VIsDefEq_uniq_same E 1 K _ _ _ _ _ wf inj wk direct beta) as [v eq].
  exact (defeq_sort_forallE_inv inj wk (ex_intro _ _ eq)).
Qed.

Section Relative.
Context {E F:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v)=Some E)
  (state:stable E F v).
Let wf := proj1 (proj2 (proj2 state)).

Theorem arrows : closed_arrows F <-> at_number F 1.
Proof.
  rewrite <- (Choice.first w add state). split.
  - intro all. apply (proj2 (@Choice.identity_exact E F W v w add state 0 [] I)).
    exact (all 0 (lam (leaf 0) (var 0)) (fun _=>strat_bottom) (leaf 0)
      (le_n 1) (fun _=>strat_bottom_typed F 0 [])).
  - intros bad U t p T sc hp. refine (proj1 (Choice.labelled_exact w add state) bad
      U [] 0 t p T I _ sc hp). intros i lt. lia.
Qed.

Theorem redex_exact : redex F <-> at_number F 1.
Proof.
  split;[|exact (generic_wrap wf)].
  intro h. apply (proj1 (Choice.first w add state)).
  destruct (safe_target W v) eqn:s;[|reflexivity]. exfalso.
  exact (safe_redex (VEnvDeclsWF_to_VEnvWF (Elim.step w add))
    (proj1 (safe_target_exact w add) s) (proj1 (proj2 state)) h).
Qed.

Theorem self_exact : VExprWF F 1 [] self <-> collapsed F.
Proof.
  unfold self,generic.
  rewrite (@SelectorSort.operator E F W v w add state 1 [] (VLParam 0)
    I (Nat.lt_0_succ 0) (VSort (VLParam 0))).
  rewrite (@selector_spectrum F 1 (above (VLParam 0)) wf (Nat.lt_0_succ 0)).
  split;[intros [h _];exact h|intro h;split;[exact h|]].
  eexists. exact (VHasType_sort F 1 [] (VLParam 0) (Nat.lt_0_succ 0)).
Qed.

Theorem numeric k : at_number F k <->
  match ceiling v with Some n => k<=n | None => True end.
Proof.
  unfold at_number. rewrite (proj2 (proj2 (proj2 (proj2 state))) 0 _
    (strat_numeral_wf k)). unfold covers.
  rewrite (proj2 (ceiling_some (strat_numeral k) k) (vlevel_equiv_refl _)).
  clear wf. destruct (ceiling v);[apply Nat.leb_le|tauto].
Qed.

Theorem threshold n :
  ceiling v=Some n <-> at_number F n /\ ~at_number F (S n).
Proof.
  rewrite !numeric. clear wf. destruct (ceiling v) as [m|];[|intuition discriminate].
  split;[injection 1 as ->;lia|intro;f_equal;lia].
Qed.

Theorem zero : ceiling v=Some 0 <->
  ~at_number F 1 /\ ~closed_arrows F /\ ~redex F /\ ~VExprWF F 1 [] self /\
  ProbePreserves F.
Proof.
  rewrite threshold,arrows,redex_exact,self_exact.
  split.
  - intros [_ no]. split;[assumption|]. split;[assumption|]. split;[assumption|].
    split.
    + intro all. apply no. apply (proj1 redex_exact).
      apply (proj2 (all 1 [] _ _ _ I)). cbn. repeat split;lia.
    + intro yes. exfalso. exact (no (proj1 redex_exact yes)).
  - intros [no _]. exact (conj (at_zero wf) no).
Qed.

Theorem middle n : ceiling v=Some (S n) <->
  at_number F (S n) /\ ~at_number F (S (S n)) /\ closed_arrows F /\
  labelled_programs F /\ redex F /\ ~reduct F /\ ~VExprWF F 1 [] self /\
  ~ProbePreserves F /\ ~HeadPreserves F /\ ~ParallelSound F.
Proof.
  split;[|intros [low [high _]];exact (proj2 (threshold _) (conj low high))].
  intro cut. destruct (proj1 (threshold _) cut) as [low high].
  pose proof (@downward F (S n) 1 wf ltac:(lia) low) as one.
  assert (no:~collapsed F).
  { intro c. pose proof (proj1 (proj1 (proj2 (proj2 (proj2 state)))) c). congruence. }
  assert (probe:~ProbePreserves F) by (intro h;exact (no (proj1 (probe_collapse wf one) h))).
  split;[exact low|]. split;[exact high|]. split;[exact (proj2 arrows one)|].
  split;[exact (proj1 (Choice.labelled_exact w add state) (proj2 (Choice.first w add state) one))|].
  split;[exact (proj2 redex_exact one)|].
  split;[intro r;exact (no (proj1 (bottom_sort_test wf) r))|].
  split;[intro s;exact (no (proj1 self_exact s))|].
  split;[exact probe|]. split;[intro h;exact (probe (head_probe h))|].
  intro h. exact (probe (head_probe (parallel_head h))).
Qed.

Theorem top : ceiling v=None <->
  collapsed F /\ (forall n,at_number F n) /\ closed_arrows F /\ labelled_programs F /\
  redex F /\ reduct F /\ VExprWF F 1 [] self /\ ParallelSound F.
Proof.
  rewrite <- (proj1 (proj2 (proj2 (proj2 state)))). split;[|tauto].
  intro c. assert (all:forall n,at_number F n) by (intro n;rewrite numeric;
    rewrite (proj1 (proj1 (proj2 (proj2 (proj2 state)))) c);exact I).
  split;[exact c|]. split;[exact all|]. split;[exact (proj2 arrows (all 1))|].
  split;[exact (proj1 (Choice.labelled_exact w add state) (proj2 (Choice.first w add state) (all 1)))|].
  split;[exact (proj2 redex_exact (all 1))|]. split;[exact (proj2 (bottom_sort_test wf) c)|].
  exact (conj (proj2 self_exact c) (collapse_parallel c)).
Qed.
(** The two judgments alone distinguish zero, positive finite and
    unbounded target levels. No classification oracle on programs or
    independent check of global preservation is required. *)
Theorem distinguish :
  (~redex F <-> ceiling v=Some 0) /\
  (redex F /\ ~VExprWF F 1 [] self <-> exists n,ceiling v=Some (S n)) /\
  (VExprWF F 1 [] self <-> ceiling v=None).
Proof.
  rewrite !redex_exact,!numeric,!self_exact,!(proj1 (proj2 (proj2 (proj2 state)))).
  clear wf. destruct (ceiling v) as [[|n]|].
  - split;[split;[reflexivity|lia]|]. split;[|tauto].
    split;[intros [le _];lia|intros [i eq];discriminate].
  - split;[split;[lia|discriminate]|]. split;[|tauto].
    split;[intro;now exists n|intro;split;[lia|discriminate]].
  - split;[intuition discriminate|]. split;[|tauto].
    split;[intros [_ no];contradiction|intros [i eq];discriminate].
Qed.

Theorem preservation : closed_arrows F ->
  (ProbePreserves F <-> VExprWF F 1 [] self) /\
  (HeadPreserves F <-> VExprWF F 1 [] self) /\
  (ParallelSound F <-> VExprWF F 1 [] self).
Proof.
  intro all. rewrite !self_exact.
  pose proof (probe_collapse wf (proj1 arrows all)) as probe.
  split;[exact probe|]. split.
  - split;[intro h;exact (proj1 probe (head_probe h))|].
    intro c. exact (parallel_head (collapse_parallel c)).
  - split;[intro h;exact (proj1 probe (head_probe (parallel_head h)))|].
    exact (@collapse_parallel F).
Qed.
End Relative.

Print Assumptions safe_redex.
Print Assumptions arrows.
Print Assumptions redex_exact.
Print Assumptions self_exact.
Print Assumptions numeric.
Print Assumptions threshold.
Print Assumptions zero.
Print Assumptions middle.
Print Assumptions top.
Print Assumptions distinguish.
Print Assumptions preservation.
