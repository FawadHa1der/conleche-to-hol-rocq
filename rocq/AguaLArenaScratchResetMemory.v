(** Direct memory port of vacW/vacL/preMem/resetMem for successful reset.
    Modular cursors and out-of-range set64 behavior are retained; no layout or
    totality property is built into these definitions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaSlots AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop
  AguaLArenaGrowZeroMemory AguaLArenaScratchResetCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaSlots AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop
  AguaLArenaGrowZeroMemory AguaLArenaScratchResetCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetMemory.
Fixpoint scratchZeroMemory sa n tier cursor m := match n with
  | O => m
  | Datatypes.S rest => scratchZeroMemory sa rest tier (add cursor (W 8))
      (zeroStoresMem sa m tier cursor zeroOffsets)
  end.
Definition scratchVacMemory sa m :=
  scratchZeroMemory sa
    (Z.to_nat (U (evalBin BShr (slotCount sa m (W 1)) (W 2))))
    (W 1) (slotStart sa m (W 1)) m.
(* Keep the fold equations independent of computing a concrete loop count. *)
Fixpoint scratchFold (vacate : nat -> mem -> mem) arrays m := match arrays with
  | [] => m
  | sa :: rest => scratchFold vacate rest (vacate sa m)
  end.
Definition scratchVacList := scratchFold scratchVacMemory.
Lemma scratch_fold_step vacate sa rest m :
  scratchFold vacate (sa::rest) m=scratchFold vacate rest (vacate sa m).
Proof. reflexivity. Qed.
Lemma scratch_vac_list_step sa rest m :
  scratchVacList (sa::rest) m=scratchVacList rest (scratchVacMemory sa m).
Proof. exact (scratch_fold_step scratchVacMemory sa rest m). Qed.
Definition scratchPreMemory m :=
  if U scratchLimit <=? U (readWord m (tier0 1) (W 62)) then
    set64 (scratchVacList scratchSlots m) (tier0 1) (W 62) (W 0)
  else m.
Fixpoint scratchZeroCtlMemory controls m := match controls with
  | [] => m
  | address :: rest => scratchZeroCtlMemory rest
      (set64 m (tier0 1) (W address) (W 0))
  end.
Definition scratchMemoryA m f :=
  scratchZeroCtlMemory scratchCounts
    (set64 (set64 m (tier0 1) (W 62)
      (add (readWord m (tier0 1) (W 62)) scratchEpochStep)) (tier0 1) (W 1) f).
Definition scratchSavedMemory m :=
  if eqb (evalBin BShr (readWord m (tier0 1) (W 0)) (W 40)) (W 0) then
    set64 m (tier0 62) (W 0) (readWord m (tier0 1) (W 0))
  else m.
Definition scratchTopMemory m f :=
  let saved := scratchSavedMemory m in
  set64 saved (tier0 1) (W 0)
    (if negb (eqb f (W 0)) then scratchPoolBase
     else readWord saved (tier0 62) (W 0)).
Definition scratchTailMemory m f := scratchTopMemory (scratchMemoryA m f) f.
Definition scratchResetMemory m f := scratchTailMemory (scratchPreMemory m) f.

Local Opaque W U add sub.
Theorem scratch_zero_iterations_heap sa n s :
  heap (zeroIterations sa n s)=
  scratchZeroMemory sa n (locals s 0) (locals s 7) (heap s).
Proof.
  revert s; induction n as [|n IH]; intro s; [reflexivity|].
  cbn [zeroIterations scratchZeroMemory]; rewrite IH.
  reflexivity.
Qed.
Lemma scratch_zero_stores_other sa offsets m tier cursor a :
  a<>tierA sa tier -> words (zeroStoresMem sa m tier cursor offsets) a=words m a.
Proof.
  intro Different; revert m; induction offsets as [|off rest IH]; intro m;
    [reflexivity|].
  cbn [zeroStoresMem]; rewrite IH; cbn [set64 words].
  destruct (tierEq a (tierA sa tier)) eqn:Eq; [|reflexivity].
  apply AguaLBceFacts.AguaLBceFacts.tierEq_eq in Eq; contradiction.
Qed.
Theorem scratch_zero_memory_frame sa n tier cursor m :
  (forall a, List.length (words (scratchZeroMemory sa n tier cursor m) a)=
    List.length (words m a)) /\
  (forall a, bytes (scratchZeroMemory sa n tier cursor m) a=bytes m a) /\
  (forall g, globals (scratchZeroMemory sa n tier cursor m) g=globals m g) /\
  (forall a, a<>tierA sa tier ->
    words (scratchZeroMemory sa n tier cursor m) a=words m a).
Proof.
  revert cursor m; induction n as [|n IH]; intros cursor m.
  - repeat split; intros; reflexivity.
  - cbn [scratchZeroMemory].
    destruct (IH (add cursor (W 8)) (zeroStoresMem sa m tier cursor zeroOffsets))
      as [Sizes [Bytes [Globals Other]]].
    split; [intro a; rewrite Sizes,zero_stores_size; reflexivity|].
    split; [intro a; rewrite Bytes,zero_stores_bytes; reflexivity|].
    split; [intro g; rewrite Globals,zero_stores_globals; reflexivity|].
    intros a Different; rewrite Other by exact Different.
    apply scratch_zero_stores_other; exact Different.
Qed.
End AguaLArenaScratchResetMemory.
