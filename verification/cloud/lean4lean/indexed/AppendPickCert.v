(** Declarative extension over a selected prefix. Certification forces
    all new names to be fresh, even with unrelated declarations. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData PickTable.
From Joint Require BottomAdmit BottomHistory SeedAdmit SeedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From Joint Require Import AppendPickCore PickCert.
From Joint Require PickRead AppendPickAdmit PickAdmit ComposeAdmit.

Section Given.
Variables (ns:list name) (a:Arrows.tree) (gs:graph) (env:environment) (tr:list VDecl) (E:VEnv).
Hypothesis start:ready ns a env gs.
Hypothesis state:certified env tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma checked G w x : below (length gs) w ->
  VHasType E 0 (telescope G) x (A a) ->
  VHasType E 0 (telescope G) (invoke ns w x) (A a).
Proof.
  intro bounded. induction bounded as [|i w lt _ ih];intro ty;[exact ty|].
  destruct (@PickRead.lookup ns a env gs i (proj1 start) lt) as [u one].
  pose proof (@SeedDelta.constant _ tr E G state (at_name ns i) exposed (D a) _ one) as head.
  unfold D in head. rewrite fork in head.
  pose proof (VHasType_app head (ih ty)) as app. now rewrite fixed in app.
Qed.

Lemma necessary G w x : below (length ns) w ->
  VExprWF E 0 (telescope G) (invoke ns w x) -> below (length gs) w.
Proof.
  intro bounded. induction bounded as [|i u small _ ih];[intro;constructor|].
  intros [T ty]. cbn [invoke] in ty.
  pose proof (BottomWorld.valid wf 0 G) as ctx.
  destruct (VHasType_app_inv wf ctx ty) as (X & Y & head & arg).
  constructor;[|exact (ih (ex_intro _ _ arg))].
  destruct (VHasType_const_inv wf ctx head) as [c [found _]].
  apply Nat.nle_gt. intro bad.
  assert (gone:find_decl (at_name ns i) env=None) by (apply (proj2 start);auto).
  apply (proj1 (all_names (proj1 (proj2 (recover state))) (at_name ns i))) in gone.
  congruence.
Qed.

Theorem abstraction w : below (length ns) w ->
  (VHasType E 0 [] (fn ns a w) (A (D a)) <-> below (length gs) w).
Proof.
  intro small. split.
  - intro ty. exact (@necessary [a] w (VBVar 0) small
      (proj2 (VHasType_lam_inv wf (BottomWorld.valid wf 0 []) ty))).
  - intro bounded. unfold D. rewrite fork.
    apply (VHasType_lam (formed wf 0 [] a)).
    apply (@checked [a] w _ bounded). apply VHasType_bvar.
    exact (@at_slot [a] 0 a eq_refl).
Qed.
End Given.

Theorem extension ns a gs env tr E w : ready ns a env gs -> length gs<length ns ->
  below (length ns) w -> certified env tr E ->
  (certifiable (node ns a (length gs) w::env) <-> below (length gs) w).
Proof.
  intros start lt small state.
  rewrite <- (@abstraction ns a gs env tr E start state w small).
  pose proof ((proj2 start) (length gs) (le_n _) lt) as new.
  exact (certificate_iff state new (BottomAdmit.read_header (D a))
    (read_value ns a w) (s:=exposed) ltac:(discriminate)).
Qed.

Section Batch.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (old:graph).

Lemma pieces more : chunks env -> chunks (install ns a env old more).
Proof. intro parts. induction more;[exact parts|now apply constant_ok]. Qed.

Lemma peel more : realizable (install ns a env old more) ->
  realizable env /\ AppendPickAdmit.clean ns a env old more.
Proof.
  induction more as [|w gs ih];[intro;split;[assumption|exact I]|].
  intro whole.
  destruct (@SeedAdmit.peel (install ns a env old gs) (at_name ns (length (gs++old))) exposed
    (D a) (value ns a w) whole) as [real fresh].
  destruct (ih real) as [ok safe]. split;[assumption|now split].
Qed.

Hypothesis parts:chunks env.

Theorem prefix_cert more : separate ns -> ready ns a env old -> valid old ->
  length (more++old)<=length ns -> Forall (below (length ns)) more ->
  (certifiable (install ns a env old more) <-> certifiable env /\ valid (more++old)).
Proof.
  intros sep start good len bound. induction bound as [|w gs small _ ih].
  - cbn [install List.app]. tauto.
  - cbn [List.app length] in len. specialize (ih ltac:(lia)).
    pose proof (@after ns a env old gs sep start ltac:(lia)) as next.
    split.
    + intro whole.
      pose proof (proj1 (@SeedAdmit.peel (install ns a env old gs) (at_name ns (length (gs++old))) exposed
        (D a) (value ns a w) (realize whole))) as real.
      pose proof (proj2 (BottomHistory.validation (pieces gs parts)) real) as prev.
      destruct (proj1 ih prev) as [base valid]. split;[assumption|].
      split;[|assumption]. destruct prev as (tr & E & state).
      exact (proj1 (@extension ns a (gs++old) _ tr E w next len small state) whole).
    + intros [base [bounded prev]]. destruct (proj2 ih (conj base prev)) as (tr & E & state).
      exact (proj2 (@extension ns a (gs++old) _ tr E w next len small state) bounded).
Qed.

Theorem cert more : length (more++old)=length ns -> Forall (below (length ns)) more ->
  PickRead.accept (firstn (length old) ns) a env=Some old ->
  (certifiable (install ns a env old more) <->
   certifiable env /\ separate ns /\ clear_at ns env (length old) (length ns) /\ valid (more++old)).
Proof.
  intros len bound read.
  apply initial in read as [distinct [good seen]];[|rewrite length_app in len;lia].
  split.
  - intro ok.
    destruct (peel (realize ok)) as [_ clean].
    destruct (AppendPickAdmit.guards seen distinct clean) as [sep absent].
    rewrite len in sep,absent. apply AppendPickCore.unique in sep.
    apply (@prefix_cert more sep (conj seen absent) good ltac:(lia) bound) in ok. tauto.
  - intros [base [sep [absent valid]]].
    exact (proj2 (@prefix_cert more sep (conj seen absent) good ltac:(lia) bound) (conj base valid)).
Qed.

Theorem bridge more f out : length (more++old)=length ns -> Forall (below (length ns)) more ->
  PickRead.accept (firstn (length old) ns) a env=Some old ->
  (certifiable env /\ check_declarations f env (requests ns a old more)=Accept out <->
   range ns (length old) (length ns) PickAdmit.ordinary /\ certifiable out /\
   ComposeAdmit.limit a more<=f /\ out=install ns a env old more).
Proof.
  intros len bound read. rewrite (@AppendPickAdmit.public ns a env old more f out len bound read).
  split.
  - intros [base [sep [absent [free [good [room ->]]]]]].
    rewrite (@cert more len bound read). auto 8.
  - intros [free [ok [room ->]]]. rewrite (@cert more len bound read) in ok. tauto.
Qed.

End Batch.
Print Assumptions checked.
Print Assumptions necessary.
Print Assumptions abstraction.
Print Assumptions extension.
Print Assumptions pieces.
Print Assumptions peel.
Print Assumptions prefix_cert.
Print Assumptions cert.
Print Assumptions bridge.
