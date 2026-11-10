(** The pinned loader's exact source heap: input 243, pin data 244, and zero
    words for every tiered array. Undeclared word arrays are not truncated. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry.
Import ListNotations X64Words AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiInitialHeap.
Definition inputArray : nat := 243.
Definition pinsArray : nat := 244.
Definition abiIO t := dom8 t inputArray && Nat.eqb (pos8 t inputArray) 0 &&
  dom8 t pinsArray && Nat.eqb (pos8 t pinsArray) 1.
Definition loadHeap input pins sz := AguaL.Mem
  (fun a=>if Nat.eqb a inputArray then input else if Nat.eqb a pinsArray then pins else [])
  (fun a=>repeat (W 0%Z) (sz a)) (fun _=>W 0%Z).
Definition initialHeap t input pins := loadHeap input pins (abiSz t).
Lemma abi_io_parts t : abiIO t=true -> dom8 t inputArray=true /\ pos8 t inputArray=0 /\
  dom8 t pinsArray=true /\ pos8 t pinsArray=1.
Proof. unfold abiIO; rewrite !andb_true_iff,!Nat.eqb_eq; tauto. Qed.
Theorem abi_byte_cases t a : abiIO t=true -> nb t=2 -> dom8 t a=true ->
  (a=inputArray /\ pos8 t a=0) \/ (a=pinsArray /\ pos8 t a=1).
Proof.
  intros IO NB Dom; destruct (@abi_io_parts t IO) as [Input [InputPos [Pins PinsPos]]].
  pose proof (@table_pos8_bounds t a Dom) as Bound; rewrite NB in Bound.
  pose proof (@table_wAt_pos8 t a Dom) as Array.
  assert (Cases:pos8 t a=0 \/ pos8 t a=1) by lia; destruct Cases as [Zero|One].
  - left; split; [|exact Zero].
    pose proof (@table_wAt_pos8 t inputArray Input) as Eq; rewrite Zero in Array; rewrite InputPos in Eq.
    assert (AguaL.tier0 a=AguaL.tier0 inputArray) by congruence; apply (f_equal AguaL.arr) in H; exact H.
  - right; split; [|exact One].
    pose proof (@table_wAt_pos8 t pinsArray Pins) as Eq; rewrite One in Array; rewrite PinsPos in Eq.
    assert (AguaL.tier0 a=AguaL.tier0 pinsArray) by congruence; apply (f_equal AguaL.arr) in H; exact H.
Qed.
Theorem initial_heap_bytes_input t input pins : AguaL.bytes (initialHeap t input pins) inputArray=input.
Proof. reflexivity. Qed.
Theorem initial_heap_bytes_pins t input pins : AguaL.bytes (initialHeap t input pins) pinsArray=pins.
Proof. reflexivity. Qed.
Theorem initial_heap_byte_size t base inputPointer pinPointer input pins a : abiTabOk t=true -> abiIO t=true -> dom8 t a=true ->
  List.length (AguaL.bytes (initialHeap t input pins) a)=
    arraySize (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) (pos8 t a).
Proof.
  intros Check IO Dom; destruct (@abi_table_checked t Check) as [NB _].
  destruct (@abi_byte_cases t a IO NB Dom) as [[-> Pos]|[-> Pos]]; rewrite Pos;
    [rewrite initial_heap_bytes_input|rewrite initial_heap_bytes_pins]; reflexivity.
Qed.
Theorem initial_heap_word_size t base inputPointer pinPointer input pins a : abiTabOk t=true -> dom64 t a=true ->
  List.length (AguaL.words (initialHeap t input pins) a)=
    arraySize (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) (pos64 t a).
Proof.
  intros Check Dom; destruct (@abi_table_checked t Check) as [NB _].
  pose proof (@table_pos64_bounds t a Dom) as Bounds.
  change (List.length (repeat (W 0%Z) (abiSz t a))=
    arraySize (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) (pos64 t a)).
  rewrite repeat_length,abi_layout_word_size by lia.
  rewrite table_wAt_pos64 by exact Dom; reflexivity.
Qed.
Print Assumptions initial_heap_word_size.
End AguaLAbiInitialHeap.
