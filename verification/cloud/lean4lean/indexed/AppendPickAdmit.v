(** Exact public admission of a batch over an already recognized
    projection of a mixed environment. No name guard on old rows. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations Primitives.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable ComposeInfer ComposeAdmit MotiveDeclHistory.
From Joint Require PickInfer PickCert BottomEntry HorizonAdmit GateAdmit AfterRun.

From Joint Require Import AppendPickCore.
From Joint Require PickAdmit AppendPickInfer PickRead.

Section Step.
Variables (ns:list name) (a:Arrows.tree) (gs:graph) (env:environment).
Hypothesis state:ready ns a env gs.
Hypothesis free:PickAdmit.ordinary (at_name ns (length gs)).

Theorem step w f : length gs<length ns -> below (length ns) w ->
  admit f env (request ns a (length gs) w)=
    if 2<=?f then
      if test (length gs) w then
        if price a w<=?f then Accept ((node ns a (length gs) w::env)) else Decline OutOfFuel
      else Reject UnknownConstant
    else Decline OutOfFuel.
Proof.
  intros lt bound.
  unfold request,exposed,submit,admit,checked_constant.
  rewrite BottomEntry.head,((proj2 state) (length gs) (le_n _) lt).
  rewrite HorizonAdmit.ordinary by exact free.
  destruct (2<=?f) eqn:enough;[|reflexivity]. cbn [Syntax.bind].
  rewrite (GateAdmit.scope_of_read (PickCert.read_value ns a w)),
    (@AppendPickInfer.checking ns a gs env state w f bound),enough.
  destruct (test _ _),(price a w<=?f);reflexivity.
Qed.

Lemma insert w f out : length gs<length ns -> below (length ns) w ->
  (admit f env (request ns a (length gs) w)=Accept out <->
  below (length gs) w /\ price a w<=f /\ out=(node ns a (length gs) w::env)).
Proof.
  intros lt bound. rewrite (@step w f lt bound).
  pose proof (two a w). rewrite <-inside. unfold test.
  destruct (Nat.leb_spec 2 f), (forallb _ w), (Nat.leb_spec (price a w) f);
    split;try discriminate;try (intros [_ [le _]];lia);try (intros [bad _];discriminate);
    try (intros [_ [_ ->]];reflexivity).
  intro eq. injection eq as <-. auto.
Qed.

End Step.

Section Batch.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (old:graph).

Fixpoint clean (more:graph) : Prop :=
  match more with
  | [] => True
  | w::xs => clean xs /\ find_decl (at_name ns (length (xs++old))) (install ns a env old xs)=None
  end.

Lemma guards more : PickRead.visible ns a env old -> distinct_to ns (length old) ->
  clean more ->
  distinct_to ns (length (more++old)) /\ clear_at ns env (length old) (length (more++old)).
Proof.
  intros seen sep. induction more as [|w xs ih].
  - intro. split;[exact sep|]. cbn [List.app]. intros i le lt. lia.
  - intros [prior new]. destruct (ih prior) as [diff free].
    cbn [List.app length]. split.
    + intros i j lt le. destruct (Nat.eq_dec j (length (xs++old))) as [->|ne].
      * intro eq. rewrite <-eq in new.
        exact (@initial_hit ns a env old xs seen i lt new).
      * apply diff;lia.
    + unfold clear_at. apply carry. split;[assumption|].
      exact (@AppendPickCore.empty ns a env old xs _ new).
Qed.

Lemma administrative more f out :
  check_declarations f env (requests ns a old more)=Accept out ->
  out=install ns a env old more /\ clean more /\
  range ns (length old) (length (more++old)) PickAdmit.ordinary.
Proof.
  induction more as [|w xs ih] in out|-*.
  - intro ok. injection ok as <-. split;[reflexivity|]. split;[exact I|].
    cbn [List.app]. intros i le lt. lia.
  - cbn [requests]. rewrite AfterRun.snoc. intros [mid [prev next]].
    destruct (ih mid prev) as [-> [unique allowed]].
    apply PickAdmit.guard in next as [free [new ->]].
    split;[reflexivity|]. split;[now split|].
    cbn [List.app length]. now apply carry.
Qed.

Theorem prefix_public more f out :
  separate ns -> range ns (length old) (length ns) PickAdmit.ordinary ->
  ready ns a env old -> valid old ->
  length (more++old)<=length ns -> Forall (below (length ns)) more ->
  (check_declarations f env (requests ns a old more)=Accept out <->
  valid (more++old) /\ limit a more<=f /\ out=install ns a env old more).
Proof.
  intros sep allowed start good len bound. revert out. induction bound as [|w gs small _ ih];intro out.
  - split;[intro eq;injection eq as <-;split;[exact good|split;[apply Nat.le_0_l|reflexivity]]|].
    intros [_ [_ ->]]. reflexivity.
  - cbn [List.app length] in len. cbn [List.app requests valid limit install].
    rewrite AfterRun.snoc,Nat.max_lub_iff.
    pose proof (@after ns a env old gs sep start ltac:(lia)) as state.
    pose proof (allowed (length (gs++old)) ltac:(rewrite length_app;lia) len) as free.
    pose proof (@insert ns a (gs++old) _ state free w f out len small) as last.
    split.
    + intros [mid [prev next]]. apply (ih ltac:(lia)) in prev as [ok [room ->]].
      apply last in next. tauto.
    + intros [[hit ok] [[le room] eq]]. exists (install ns a env old gs).
      rewrite (ih ltac:(lia)),last. auto.
Qed.

Theorem public more f out : length (more++old)=length ns ->
  Forall (below (length ns)) more ->
  PickRead.accept (firstn (length old) ns) a env=Some old ->
  (check_declarations f env (requests ns a old more)=Accept out <->
   separate ns /\ clear_at ns env (length old) (length ns) /\
   range ns (length old) (length ns) PickAdmit.ordinary /\
   valid (more++old) /\ limit a more<=f /\ out=install ns a env old more).
Proof.
  intros len bound read.
  apply initial in read as [distinct [good seen]];[|rewrite length_app in len;lia].
  split.
  - intro ok. destruct (@administrative more f out ok) as [_ [fresh free]].
    destruct (guards seen distinct fresh) as [sep absent].
    rewrite len in sep,absent,free. apply AppendPickCore.unique in sep.
    split;[assumption|]. split;[assumption|]. split;[assumption|].
    exact (proj1 (@prefix_public more f out sep free (conj seen absent) good ltac:(lia) bound) ok).
  - intros [sep [absent [free rest]]].
    exact (proj2 (@prefix_public more f out sep free (conj seen absent) good ltac:(lia) bound) rest).
Qed.

End Batch.
Print Assumptions step.
Print Assumptions insert.
Print Assumptions guards.
Print Assumptions administrative.
Print Assumptions prefix_public.
Print Assumptions public.
