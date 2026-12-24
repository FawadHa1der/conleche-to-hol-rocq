(** The board with a conditional signal gives a second transcript of
    the same minimal length. Its separating tests concern individual
    markers or a single enabled signal line. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation solves h k := (DepthTotal.bounded h k 0).

From Joint Require FlatLoud.

Definition quiet h k := SignalRouteBoard.base h k 0.
Definition change h k i := SignalRoutePay.edit h k 0 i.
Definition separates h k i x := val x (change h k i)<>val x (quiet h k).

Lemma level h k js z : depth z=0 -> depth (table h k js z)=0.
Proof.
  intro low. induction js as [|j js ih];[apply peak0|].
  cbn [table depth]. unfold cell. rewrite ih. destruct (j=?k);
    [rewrite gates,low|cbn [depth];rewrite low];reflexivity.
Qed.

Lemma base_depth h k js : depth (input h k 0 js)=0.
Proof. unfold input. cbn [depth]. now rewrite !level by reflexivity. Qed.

Lemma change_depth h k i : depth (change h k i)=0.
Proof.
  unfold change,SignalRoutePay.edit. destruct (i<?h);[|apply base_depth].
  unfold mute,SignalRouteBoard.base. cbn [depth].
  now rewrite base_depth,DepthFloor.other_zero.
Qed.

Lemma negative h k n (a:machine n) : 0<h -> solves h k a -> run a (quiet h k)<>true.
Proof.
  intros pos ok. pose proof (@SignalRouteBoard.scoped h k 0 _ (@SignalRouteBoard.ok k)) as wf.
  unfold quiet,SignalRouteBoard.base. rewrite (ok _ wf ltac:(rewrite base_depth;lia)),
    (@DepthSmall.shallow h k _ wf ltac:(rewrite base_depth;lia)).
  intros [_ alt]. destruct (@paid_all h k 0 pos) as [ax rt]. destruct alt;[now apply ax|now apply rt].
Qed.

Lemma positive h k n (a:machine n) i : 0<h -> solves h k a -> i<width h k ->
  run a (change h k i)=true.
Proof.
  intros pos ok small. destruct (@SignalRouteGame.allowed h k 0 i pos small)
    as [wf rest]. pose proof (change_depth h k i).
  apply (ok (change h k i) wf ltac:(lia)),(@DepthSmall.shallow h k (change h k i) wf ltac:(lia)).
  exact rest.
Qed.

Lemma apart h k : 1<h -> EscapePack.apart (width h k) (separates h k).
Proof.
  intros many i j x il jl. exact (@SignalRoutePay.unique h k 0 x i j many il jl).
Qed.

Lemma cover h k n (a:machine n) : 0<h -> solves h k a ->
  EscapePack.covers (width h k) (separates h k) (transcript a (quiet h k)).
Proof.
  intros pos ok i lt. apply HiddenCount.separate.
  rewrite (@positive h k n a i pos ok lt). pose proof (@negative h k n a pos ok). congruence.
Qed.

Lemma quiet_spare h k x : 1<h ->
  (active h k x=true /\ nth (h+k) x 0=0 \/
    active h k x=false /\ val x (peak (h+k))=0) ->
  EscapePack.spare (width h k) (separates h k) x.
Proof.
  intros many unused i il. unfold separates,change,quiet,SignalRoutePay.edit.
  destruct (Nat.ltb_spec i h) as [lt|ge];intro diff.
  - apply muted in diff;[|assumption|assumption]. destruct unused;intuition congruence || lia.
  - apply unseen in diff. destruct unused;intuition congruence || lia.
Qed.

Print Assumptions level.
Print Assumptions base_depth.
Print Assumptions change_depth.
Print Assumptions negative.
Print Assumptions positive.
Print Assumptions apart.
Print Assumptions cover.
Print Assumptions quiet_spare.
