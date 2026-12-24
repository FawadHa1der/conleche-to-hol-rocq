(** A fixed query list can be played on all of the depth-zero
    separating levels, even when they lead adaptive searches down
    different branches. *)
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

From Joint Require FlatLoud FlatQuiet FlatCost GuardRaise PeakStatic.
Local Abbreviation answer := PeakStatic.answer.

Definition works h k D qs (read:list nat->bool) :=
  forall u,vlevel_wf (width h k) u -> depth u<=D ->
    (read (answer qs u)=true <-> total h k u).

Fixpoint ask (qs:list (list nat)) (read:list nat->bool) : machine (length qs) :=
  match qs with
  | []=>stop (read [])
  | x::xs=>query x (fun z=>ask xs (fun rs=>read (z::rs)))
  end.

Lemma plays qs read u : run (ask qs read) u=read (answer qs u) /\ transcript (ask qs read) u=qs.
Proof.
  revert read. induction qs as [|x xs ih];intro read;[now split|].
  cbn [run ask transcript]. destruct (ih (fun rs=>read (val x u::rs))) as [eq path].
  now rewrite eq,path.
Qed.

Lemma zero h k D qs read : works h k D qs read -> solves h k (ask qs read).
Proof. intros ok u wf small. rewrite (proj1 (plays _ _ _)). apply ok;auto;lia. Qed.

Definition ray h k j x :=
  val x (erase h k 0 j)<>val x (SignalRouteBoard.base h k 0).

Lemma force h k n (a:machine n) j : 0<h -> solves h k a -> j<=k ->
  exists x, In x (transcript a (FlatQuiet.quiet h k)) /\ ray h k j x.
Proof.
  intros pos ok le. apply (@HiddenCount.separate n a _ (erase h k 0 j)).
  pose proof (@FlatQuiet.negative h k n a pos ok) as no.
  pose proof (@FlatQuiet.positive h k n a (h+j) pos ok ltac:(unfold width;lia)) as yes.
  unfold FlatQuiet.change,SignalRoutePay.edit in yes.
  rewrite (proj2 (Nat.ltb_ge (h+j) h) ltac:(lia)) in yes.
  replace (h+j-h) with j in yes by lia. congruence.
Qed.

Definition tag h k i x :=
  if i<?h+k then FlatLoud.alone (width h k) i x else ray h k (i-(h+k)) x.

Lemma disjoint h k : EscapePack.apart (width h k+k) (tag h k).
Proof.
  intros i j x il jl. unfold tag,width in *.
  destruct (Nat.ltb_spec i (h+k)),(Nat.ltb_spec j (h+k));intros a b.
  - exact (@FlatLoud.unique _ j x i b ltac:(lia) (proj1 a)).
  - apply unseen in b as [_ [lit _]].
    pose proof (@FlatLoud.unique _ _ _ _ a (Nat.lt_succ_diag_r _) lit). lia.
  - apply unseen in a as [_ [lit _]].
    pose proof (@FlatLoud.unique _ _ _ _ b (Nat.lt_succ_diag_r _) lit). lia.
  - apply unseen in a as [on [_ l]],b as [_ [_ r]].
    apply existsb_exists in on as [m [mem hot]]. apply all_ids in mem.
    specialize (l _ mem hot). specialize (r _ mem hot). lia.
Qed.

Lemma cover h k D qs read : 0<h -> works h k D qs read ->
  EscapePack.covers (width h k+k) (tag h k) qs.
Proof.
  intros pos ok i lt. pose proof (zero ok) as sol.
  unfold tag. destruct (Nat.ltb_spec i (h+k)).
  - rewrite <-(proj2 (plays qs read (FlatLoud.loud h k))).
    now apply FlatLoud.axis_needed.
  - rewrite <-(proj2 (plays qs read (FlatQuiet.quiet h k))).
    apply force;[assumption|assumption|unfold width in lt;lia].
Qed.

Lemma spare h k x : 0<h -> val x (peak (h+k))=0 ->
  EscapePack.spare (width h k+k) (tag h k) x.
Proof.
  intros pos off i il. unfold tag. destruct (Nat.ltb_spec i (h+k));intro use.
  - pose proof (@peak_lower (h+k) x i ltac:(lia)). destruct use;lia.
  - apply unseen in use as [on _]. apply existsb_exists in on as [j [mem hot]].
    apply all_ids in mem. destruct (Nat.eq_dec j k) as [->|ne].
    + apply opened in hot. pose proof (proj1 (GuardLimit.full h x) hot 0 pos).
      pose proof (@peak_lower (h+k) x 0 ltac:(lia)). lia.
    + unfold live in hot. rewrite (proj2 (Nat.eqb_neq _ _) ne),Nat.ltb_lt in hot.
      pose proof (@peak_lower (h+k) x (h+j) ltac:(lia)). lia.
Qed.

Print Assumptions plays.
Print Assumptions zero.
Print Assumptions force.
Print Assumptions disjoint.
Print Assumptions cover.
Print Assumptions spare.
