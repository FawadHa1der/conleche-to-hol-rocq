(** Worker pool reads reduce to the payloads of existing high-tier
    universe lists and literals. No persistent slice, scratch string,
    cursor or arity premise is required at a call site. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaPoolReadback AguaLPendingLqPath
  AguaLPendingScratchPool AguaLPendingWorkerGraphCode
  AguaCheckerSourceProgram AguaLPendingPersistentSyntax AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolCursor AguaLPendingWorkerPoolSlices
  AguaLPendingWorkerInterns AguaLPendingWorkerGraphEffects.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaPoolReadback AguaLPendingLqPath
  AguaLPendingScratchPool AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolAccess.
Local Notation P := AguaCheckerSourceProgram.

Module E := AguaLPendingWorkerPoolEntry.
Module Cursors := AguaLPendingWorkerPoolCursor.
Module Slices := AguaLPendingWorkerPoolSlices.
Module I := AguaLPendingWorkerInterns.
Module G := AguaLPendingWorkerGraphEffects.

Definition Old m t c j k := forall i,
  U i < U (count (constructorSchema c) m (W 1)) ->
  let offset := field (constructorSchema c) m (W 1) i (W j) in
  let len := field (constructorSchema c) m (W 1) i (W k) in
  poolWords t offset len = poolWords m offset len.
Definition Payloads m t := Old m t CLevels 0 1 /\ Old m t CLit 1 2.

Lemma both m t c j k :
  AguaLPendingPersistentSyntax.Slices m t c j k -> Old m t c j k -> Slices.Slice m t c j k.
Proof.
  intros Low High u i Tier Live.
  destruct (tier_small_cases _ Tier) as [ -> | -> ]; [exact (Low i Live)|exact (High i Live)].
Qed.
Lemma combined m t :
  Ready m -> E.EmptyStrings m -> High m -> Keeps m t -> Payloads m t -> Slices.Slices m t.
Proof.
  intros Before Zero Hot Keep [Ls Lit].
  destruct (slices _ _ Before Hot Keep) as [A [B D]].
  split; [|exact (conj (both _ _ _ _ _ B Ls) (both _ _ _ _ _ D Lit))].
  apply (both _ _ _ _ _ A). intros i Live.
  unfold E.EmptyStrings in Zero. rewrite Zero in Live. change (U i < 0) in Live.
  pose proof (U_range i). lia.
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Local Opaque AguaCheckerSourceProgram exec invoke.

Definition Scratch :=
  forall owner k outputs f args s values replies t,
    pool f = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    Payloads (heap s) (heap t).

Theorem live : E.node root -> E.Entry initial -> Scratch ->
  Slices.Live root fuel actual initial.
Proof.
  intros Root Entry Support owner k outputs f args s values replies t Pool Path Args Run.
  destruct (E.path _ _ _ _ _ _ _ _ Root Entry Path) as [_ [_ [_ [Before Zero]]]].
  destruct (Cursors.call _ _ _ _ _ _ _ _ _ _ _ _ _ Root Entry Pool Path Args Run) as [Hot Keep].
  exact (combined _ _ Before Zero Hot Keep (Support _ _ _ _ _ _ _ _ _ Pool Path Args Run)).
Qed.
Theorem required base : E.node root -> E.Entry initial ->
  I.Children root fuel actual initial -> Scratch ->
  G.Misses root fuel actual initial base -> G.Required root fuel actual initial base.
Proof.
  intros Root Entry Child Support Miss.
  exact (Slices.required _ _ _ _ _ Child (live Root Entry Support) Miss).
Qed.
End Root.
End AguaLPendingWorkerPoolAccess.
