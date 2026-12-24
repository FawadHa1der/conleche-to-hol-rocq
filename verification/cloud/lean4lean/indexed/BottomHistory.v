(** Original bottom encoded as a closed product. No previously
    declared family or recursor is needed, even for nonempty
    histories. Assumptions ignore the body altogether. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream Arrows LabelledProgram Universal
  ArrowReader DLeafSimple MotiveDeclHistory PureMoreTrace BottomWorld BottomView BottomAdmit.
From Joint Require LimitGate TwinHead TwinHeadSchedule DLeafDecide DLeafMachine BottomProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Chunking matters only when recovering injectivity from an
    existing realization with no explicit certificate. *)
Lemma validation env : chunks env -> (certifiable env <-> realizable env).
Proof.
  intro pieces. split;[apply realize|]. intros (tr & E & parsed & history).
  exists tr,E. constructor;try assumption.
  exact (TwinHeadSchedule.inj (TwinHead.history_ready pieces parsed history)).
Qed.

Lemma peel env n s t a : realizable (add env n s t a) ->
  realizable env /\ find_decl n env=None /\ (s<>assumption -> Arrows.scoped 0 t).
Proof.
  intros (tr & E & parsed & history). unfold add in parsed.
  pose proof (no_shadow (proj2 (PrefixMatch.from_history parsed history))) as unique.
  set (d:=entry s n [] (paint a) (body t)) in *.
  assert (name : decl_name d=n) by (destruct s;reflexivity).
  cbn [map] in unique. rewrite name in unique.
  assert (free : find_decl n env=None).
  { destruct (find_decl n env) as [c|] eqn:hit;[|reflexivity].
    destruct (PrefixMatch.lookup hit) as [mem eq]. exfalso.
    apply (proj1 (proj1 (NoDup_cons_iff _ _) unique)). rewrite eq. now apply in_map. }
  assert (kind : width d=PrefixMatchRead.plain) by (destruct s;reflexivity).
  cbn [scan] in parsed. rewrite kind in parsed.
  destruct (read_plain d) as [decl|] eqn:step;[|discriminate].
  destruct (scan env) as [ts|] eqn:prev;[|discriminate].
  injection parsed as <-. split.
  - clear name. inversion history as [|A F head tail next old];subst. now exists ts,A.
  - split;[exact free|]. intro value. unfold d,read_plain in step.
    destruct s;[contradiction|..];destruct (LimitGate.signature _) as [c|];try discriminate;
      cbn [entry decl_kind_of decl_value decl_params] in step;
      destruct (read [] 0 (body t)) as [x|] eqn:r;try discriminate;
      exact (DLeafMachine.read_scope r).
Qed.

Section Certified.
Context {env:environment} {tr:list VDecl} {E:VEnv} (state:certified env tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).

Lemma assume n t a : find_decl n env=None -> certifiable (add env n assumption t a).
Proof.
  intro fresh. pose (ci:=Build_VConstVal (Build_VConstant 0 (A a)) n).
  assert (well : VConstantWF E (vcv_const ci)).
  { pose proof (BottomWorld.formed wf 0 [] a) as typed.
    split;[now exists VLZero|].
    exact (proj1 (VIsDefEq_closedN (VEnvWF_closed wf) typed I)). }
  assert (exists F, venv_add_const E n (vcv_const ci)=Some F) as [F install].
  { unfold venv_add_const. rewrite (MotiveDeclHistory.unused state fresh). eexists;reflexivity. }
  pose proof (@VDeclWF_axiom E F ci well install) as step.
  exists (VDAxiom ci::tr),F. constructor.
  - change (scan (entry assumption n [] (paint a) (ESort LZero)::env)=Some (VDAxiom ci::tr)).
    exact (entry_scan assumption n (eq_refl : read [] 0 (ESort LZero)=Some (VSort VLZero))
      (read_header a) (parsed state)).
  - exact (VEnvDeclsWF_decl step (PrefixMatchBridge.history state)).
  - exact (scheduled_declaration wf (safe state) step I).
Qed.

Theorem histories n s t a :
  (realizable (add env n s t a) <->
   find_decl n env=None /\ (s=assumption \/ DLeafDecide.synth bit [] t=Some (classify bit a))) /\
  (certifiable (add env n s t a) <->
   find_decl n env=None /\ (s=assumption \/ DLeafDecide.synth bit [] t=Some (classify bit a))).
Proof.
  assert (necessity : realizable (add env n s t a) ->
    find_decl n env=None /\ (s=assumption \/ DLeafDecide.synth bit [] t=Some (classify bit a))).
  { intro ok. destruct (peel ok) as [_ [free scope]]. split;[assumption|].
    assert (s=assumption \/ s<>assumption) as [yes|value] by (destruct s;intuition discriminate).
    - now left.
    - right. apply (BottomProgram.accepted wf (safe state) 0).
      exact (proj1 (history_iff state free (read_header a) (read_body (scope value)) value) ok). }
  assert (sufficiency : find_decl n env=None /\
    (s=assumption \/ DLeafDecide.synth bit [] t=Some (classify bit a)) ->
    certifiable (add env n s t a)).
  { intros [free [->|yes]];[now apply assume|].
    destruct (@DLeafDecide.witness bit [] t _ yes) as [T [source _]].
    pose proof (DLeafMachine.scope source) as scope.
    exact (certify_body state free (read_header a) (read_body scope) s
      (proj1 (BottomProgram.accepted wf (safe state) 0 [] t a) yes)). }
  split;split;[exact necessity|intro h;now apply realize,sufficiency|
    intro h;now apply necessity,realize|exact sufficiency].
Qed.
End Certified.

Theorem exact env n s t a : chunks env ->
  (realizable (add env n s t a) <->
   realizable env /\ find_decl n env=None /\
   (s=assumption \/ DLeafDecide.synth bit [] t=Some (classify bit a))).
Proof.
  intro pieces. split.
  - intro ok. pose proof (proj1 (peel ok)) as old. split;[exact old|].
    destruct (proj2 (validation pieces) old) as (tr & E & state).
    exact (proj1 (proj1 (histories state n s t a)) ok).
  - intros [old good]. destruct (proj2 (validation pieces) old) as (tr & E & state).
    exact (proj2 (proj1 (histories state n s t a)) good).
Qed.

Theorem certified_exact env n s t a : chunks env ->
  (certifiable (add env n s t a) <->
   certifiable env /\ find_decl n env=None /\
   (s=assumption \/ DLeafDecide.synth bit [] t=Some (classify bit a))).
Proof.
  intro pieces. rewrite (validation pieces).
  unfold add. rewrite (validation (constant_ok _ _ _ _ _ pieces)). exact (exact n s t a pieces).
Qed.

Print Assumptions validation.
Print Assumptions peel.
Print Assumptions assume.
Print Assumptions histories.
Print Assumptions exact.
Print Assumptions certified_exact.
