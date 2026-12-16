(** Remaining obligations are reads of concrete heaps. No target graph,
    post-state observation, table growth, scratch mode or code shape is
    assumed at the interner and pool boundaries. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameLevelInvariant AguaLArenaStoreReadFrame AguaLArenaLevelGraph
  AguaLArenaLevelGraphClosed AguaLArenaLevelPhysicalNodes AguaLArenaExprReadFrame
  AguaLPendingPinPushes AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow AguaLPendingWorkerReadback
  AguaLPendingWorkerInternerFrame
  AguaCheckerSourceProgram AguaLPendingWorkerGraphEffects
  AguaLPendingPinTargets AguaLPendingPinFootprint AguaLPendingPinUnchanged
  AguaLPendingGuardLevels AguaLPendingWorkerInternerLevel AguaLPendingWorkerPoolFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameLevelInvariant AguaLArenaStoreReadFrame AguaLArenaLevelGraph
  AguaLArenaLevelGraphClosed AguaLArenaLevelPhysicalNodes AguaLArenaExprReadFrame
  AguaLPendingPinPushes AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow AguaLPendingWorkerReadback
  AguaLPendingWorkerInternerFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLeafEffects.
Local Notation P := AguaCheckerSourceProgram.

Module L := AguaLPendingWorkerInternerLevel.
Module T := AguaLPendingPinTargets.
Module F := AguaLPendingPinFootprint.
Module Uc := AguaLPendingPinUnchanged.
Module Q := AguaLPendingWorkerPoolFrame.
Module B := AguaLPendingWorkerGraphEffects.

Definition Present m x := exists n, physicalLevelView m x = Some n.
Definition InternReads c m values t := match c with
  | CZero | CParam => True
  | CSucc => Present m (hd (W 0) values)
  | CMax | CIMax => Present m (hd (W 0) values) /\ Present m (hd (W 0) (tl values))
  | CLevels => ListStable m t
  | CLit => Valid t /\ ExprStable m t
  | _ => ExprStable m t
end.

Local Opaque AguaCheckerSourceProgram exec invoke W U physicalLevelView.

Lemma present y m x : Observed y m -> Present m x -> LevelPresent (lg y) x.
Proof.
  intros [State _] [n View]. exists n.
  exact (AguaLPendingGuardLevels.node _ _ _ _ (invariant_levels _ _ _ State) View).
Qed.

Lemma level c y k values s vs t :
  constructorKind c = LevelKind -> List.length values = arity c ->
  invoke P (exec P k) (intern c) values s = Ok (vs,t) ->
  Observed y (heap s) -> InternReads c (heap s) values (heap t) ->
  T.Target c y (heap t).
Proof.
  intros Kind Len Run Seen Facts. destruct c; try discriminate Kind;
    cbn [arity] in Len.
  - destruct values; [exact (L.zero _ _ _ _ _ Run Seen)|discriminate Len].
  - destruct values as [|a [|b rest]]; try discriminate Len.
    exact (L.succ _ _ _ _ _ a Run Seen (present _ _ a Seen Facts)).
  - destruct values as [|a [|b [|d rest]]]; try discriminate Len.
    exact (L.max _ _ _ _ _ a b Run Seen
      (conj (present _ _ a Seen (proj1 Facts)) (present _ _ b Seen (proj2 Facts)))).
  - destruct values as [|a [|b [|d rest]]]; try discriminate Len.
    exact (L.imax _ _ _ _ _ a b Run Seen
      (conj (present _ _ a Seen (proj1 Facts)) (present _ _ b Seen (proj2 Facts)))).
  - destruct values as [|a [|b rest]]; try discriminate Len.
    exact (L.param _ _ _ _ _ a Run Seen).
Qed.

Lemma tags c m t :
  c <> CLit -> Footprint c m t -> Valid m -> Valid t.
Proof.
  intros Diff Frame [Low High].
  pose proof (F.other _ _ _ _ Frame Diff) as R.
  assert (Keep : forall u, U u < 2 -> ValidAt m u -> ValidAt t u).
  { intros u Small Before i Inside.
    rewrite (read_frame_count _ _ _ R u Small) in Inside.
    rewrite (expr_literal_read_frame _ _ R (Uc.pool_words _ _ _ Frame) u i).
    exact (Before i Inside). }
  exact (conj (Keep _ eq_refl Low) (Keep _ eq_refl High)).
Qed.

Lemma expression c m t values :
  constructorKind c = ExprKind -> Footprint c m t -> Valid m ->
  InternReads c m values t -> Valid t /\ ExprStable m t.
Proof.
  intros Kind Frame Initial Facts. destruct (F.cases c CLit) as [Same|Other].
  - subst c. exact Facts.
  - split; [exact (tags _ _ _ Other Frame Initial)|].
    destruct c; first [discriminate Kind|exact Facts|exfalso;apply Other;reflexivity].
Qed.

Theorem complete c k values s vs t :
  valid c = true -> List.length values = arity c ->
  invoke P (exec P k) (intern c) values s = Ok (vs,t) ->
  InternReads c (heap s) values (heap t) ->
  forall y, Observed y (heap s) -> Advance y (heap t).
Proof.
  intros Allowed Len Run Reads y Seen.
  pose proof (AguaLPendingWorkerInternerFrame.frame _ _ _ _ _ _ Allowed Run) as Frame.
  pose proof Seen as [[N L0 Inv] [Us E]].
  pose proof (Uc.names _ _ _ Frame (ng y) ltac:(unfold valid in Allowed;
    destruct (constructorKind c); discriminate) N) as N2.
  destruct (constructorKind c) eqn:Kind.
  - destruct (expression _ _ _ _ Kind Frame (from_expr _ _ E) Reads) as [Good Keep].
    destruct (expr_grow _ _ _ E Good Keep) as (expr & After & Grow).
    pose proof (Uc.levels _ _ _ Frame _ ltac:(rewrite Kind;discriminate) L0) as L2.
    pose proof (Uc.lists _ _ _ Frame _ ltac:(rewrite Kind;discriminate) Us) as U2.
    exists (Graphs (ng y) (lg y) (ul y) expr). split.
    + split; [constructor; [exact N2|exact L2|exact Inv]|exact (conj U2 After)].
    + exact (conj (fun _ _ V => V) (conj (fun _ _ _ V => V) (conj (fun _ _ V => V) Grow))).
  - unfold valid in Allowed. rewrite Kind in Allowed. discriminate Allowed.
  - pose proof (level _ _ _ _ _ _ _ Kind Len Run Seen Reads) as Target.
    unfold T.Target in Target. rewrite Kind in Target.
    destruct Target as (lv & After & Graph & Grow).
    pose proof (Uc.lists _ _ _ Frame _ ltac:(rewrite Kind;discriminate) Us) as U2.
    pose proof (Uc.expressions _ _ _ Frame _ ltac:(rewrite Kind;discriminate) E) as E2.
    exists (Graphs (ng y) lv (ul y) (eg y)). split.
    + split; [constructor; [exact N2|exact After|exact Graph]|exact (conj U2 E2)].
    + exact (conj (fun _ _ V => V) (conj Grow (conj (fun _ _ V => V) (fun _ _ V => V)))).
  - assert (Keep : ListStable (heap s) (heap t)) by (destruct c;try discriminate Kind;exact Reads).
    destruct (list_grow _ _ _ Us Keep) as (us & After & Grow).
    pose proof (Uc.levels _ _ _ Frame _ ltac:(rewrite Kind;discriminate) L0) as L2.
    pose proof (Uc.expressions _ _ _ Frame _ ltac:(rewrite Kind;discriminate) E) as E2.
    exists (Graphs (ng y) (lg y) us (eg y)). split.
    + split; [constructor; [exact N2|exact L2|exact Inv]|exact (conj After E2)].
    + exact (conj (fun _ _ V => V) (conj (fun _ _ _ V => V) (conj Grow (fun _ _ V => V)))).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Interns :=
  forall owner k outputs c args s values replies t,
    valid c = true -> c <> CZero -> c <> CParam ->
    site owner (Datatypes.S k) (Call outputs (intern c) args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) (intern c) values s = Ok (replies,t) ->
    InternReads c (heap s) values (heap t).
Definition Pools :=
  forall owner k outputs f args s values replies t,
    pool f = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    Q.PoolReads (heap s) (heap t).
Theorem leaves : Interns -> Pools -> Leaves root fuel actual initial.
Proof.
  intros Build Allocate owner k outputs f args s values replies t Select Path Args Call.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (cover _ Main) as (c & Good & Equal). subst f.
    refine (complete c k values s replies t Good
      (AguaLPendingWorkerInternerFrame.size c _ _ _ _ _ _ _ _ _ _ Path Args) Call _).
    destruct (F.cases c CZero) as [Same|Zero]; [subst c;exact I|].
    destruct (F.cases c CParam) as [Same|Param]; [subst c;exact I|].
    exact (Build _ _ _ _ _ _ _ _ _ Good Zero Param Path Args Call).
  - exact (Q.preserved _ _ _ _ _ _ Other Call
      (Allocate _ _ _ _ _ _ _ _ _ Other Path Args Call)).
Qed.
Theorem required base :
  Interns -> Pools -> B.Misses root fuel actual initial base ->
  B.Required root fuel actual initial base.
Proof. intros A C D. exact (conj (leaves A C) D). Qed.
End Root.
End AguaLPendingWorkerLeafEffects.
Print Assumptions AguaLPendingWorkerLeafEffects.complete
  AguaLPendingWorkerLeafEffects.leaves AguaLPendingWorkerLeafEffects.required.
