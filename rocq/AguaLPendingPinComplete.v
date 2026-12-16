(** Close the final level child obligation at actual pin sites. The
    constructor history is supplied by the shared frontend state before
    any worker scratch reset. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaSchemas AguaLArenaNameLevelInvariant
  AguaLArenaNameLevelState AguaLPendingGraphState AguaLPendingPinResources
  AguaLPendingPinPushes AguaLPendingPinTrees AguaLPendingPinLevelPath
  AguaLPendingPinLevelChildren
  AguaCheckerSourceProgram AguaLPendingPinChildren AguaLPendingReady
  AguaLPendingChildSites AguaLPendingPinSites AguaLPendingGraphFold.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaSchemas AguaLArenaNameLevelInvariant
  AguaLArenaNameLevelState AguaLPendingGraphState AguaLPendingPinResources
  AguaLPendingPinPushes AguaLPendingPinTrees AguaLPendingPinLevelPath
  AguaLPendingPinLevelChildren.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPinComplete.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram invoke exec U W abiFuelM.

Lemma shared names levels base : NameLevelState names levels base -> Live base.
Proof. intros [_ Stores Build]. exists levels. exact (conj Build Stores). Qed.

Lemma ready input user levels base m count :
  AguaLPendingReady.Prepared input user levels base m count -> Live base.
Proof.
  intros (names & lists & graph & decls & k & signal & first & last & _ & State & _).
  exact (shared _ _ _ State).
Qed.

Theorem remaining x fuel initial :
  Live initial -> AguaLPendingPinChildren.Remaining x fuel initial.
Proof.
  intros Start owner k outputs c args s tail replies t y Kind Path Args _ _ Before _ _.
  pose proof (restrict _ _ _ _ _ _ support Start Path _ Args) as Good.
  pose proof (invariant_levels _ _ _ (proj1 Before)) as Stores.
  destruct Kind as [E|[E|E]]; subst c.
  - intros a j Shape. subst tail.
    exact (visible _ _ _ Stores (unary_args _ _ _ Good eq_refl a j eq_refl)).
  - intros a b j Shape. subst tail.
    destruct (pair_args _ _ _ Good (or_introl eq_refl) a b j eq_refl)
      as (g & ReadyG & A & B).
    split; apply (visible _ _ _ Stores); exists g.
    + exact (conj ReadyG A).
    + exact (conj ReadyG B).
  - intros a b j Shape. subst tail.
    destruct (pair_args _ _ _ Good (or_intror eq_refl) a b j eq_refl)
      as (g & ReadyG & A & B).
    split; apply (visible _ _ _ Stores); exists g.
    + exact (conj ReadyG A).
    + exact (conj ReadyG B).
Qed.

Theorem intern x fuel first pv pinned :
  Live (heap first) -> Observed x (heap first) -> Closed x -> Resources (heap first) ->
  invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
  Current x (heap pinned).
Proof.
  intros Start Before Off Good Run.
  exact (AguaLPendingPinChildren.intern x fuel first pv pinned Before Off Good
    (remaining _ _ _ Start) Run).
Qed.

(** Keep the actual pinned heap and declaration count when handing the
    graph to the ordered installation fold. *)
Definition Sites levels base len :=
  forall x fuel first pv pinned,
    lg x = levels -> Observed x base -> Closed x ->
    abiFuelM = Datatypes.S fuel -> heap first = base ->
    invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) ->
    Resources (heap pinned) ->
    forall y, Observed y (heap pinned) -> Closed y -> Grows x y ->
      AguaLPendingGraphFold.Steps y 0 len (W 0) (heap pinned).

Theorem children levels base len :
  Live base -> Sites levels base len -> AguaLPendingChildSites.Sites levels base len.
Proof.
  intros Start Fold x fuel first pv pinned At Obs Off Depth Here Call Count.
  exact (conj (remaining x fuel base Start)
    (Fold x fuel first pv pinned At Obs Off Depth Here Call Count)).
Qed.

Theorem sufficient levels base len :
  Live base -> Sites levels base len -> AguaLPendingPinSites.Sites levels base len.
Proof.
  intros Start Fold.
  exact (AguaLPendingChildSites.sufficient _ _ _ (children levels base len Start Fold)).
Qed.
End AguaLPendingPinComplete.
Print Assumptions AguaLPendingPinComplete.ready AguaLPendingPinComplete.remaining
  AguaLPendingPinComplete.intern AguaLPendingPinComplete.children
  AguaLPendingPinComplete.sufficient.
