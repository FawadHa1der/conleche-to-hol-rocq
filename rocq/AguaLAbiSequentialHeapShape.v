(** The transformed source heap has the exact new word lengths, and every
    successful read aliases a justified word of the old heap. The header
    case uses the actual firstn prefix; undeclared arrays remain unrestricted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiSequential AguaLAbiSequentialFacts AguaLAbiSequentialMemory.
Import ListNotations X64Words AguaLBceFacts AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiSequential AguaLAbiSequentialFacts AguaLAbiSequentialMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialHeapShape.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Theorem seq_word_length t base input n pins np out hdrf ctlf hw m memory a :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true ->
  MemRel (abiLayout t base input n pins np) m memory -> dom64 t a=true ->
  List.length (AguaL.words (seqMem0 m out hdrf ctlf hw) a)=arraySize (seqLayout t base out hdrf ctlf hw) (pos64 t a).
Proof.
  intros Check Params Memory Dom; destruct (@abi_table_checked t Check) as [NB _].
  pose proof (@table_pos64_bounds t a Dom) as [Low High].
  rewrite seq_word_size by exact Low; rewrite (@table_wAt_pos64 t a Dom).
  cbn [seqMem0 AguaL.words]; destruct (seqEmpty out ctlf a); [reflexivity|].
  destruct (AguaL.tierEq a (AguaL.tier0 hdrf)).
  - destruct (seq_params_spec t out hdrf ctlf hw Params) as [Out [_ [_ [_ Bound]]]].
    pose proof (@table_pos64_bounds t (AguaL.tier0 out) Out) as [OutLow OutHigh].
    rewrite length_firstn,(mem_size64 Memory _ Out).
    change (Nat.min hw (arraySize (abiLayout t base input n pins np) (pos64 t (AguaL.tier0 out)))=hw).
    rewrite (@abi_layout_word_size t base input n pins np (pos64 t (AguaL.tier0 out)) ltac:(lia)).
    unfold abiSz; rewrite (@table_wAt_pos64 t (AguaL.tier0 out) Out),(proj1 (seq_params_tbl t out hdrf ctlf hw Params)).
    apply Nat.min_l,Bound.
  - rewrite (mem_size64 Memory _ Dom).
    change (arraySize (abiLayout t base input n pins np) (pos64 t a)=abiSz t a).
    rewrite (@abi_layout_word_size t base input n pins np (pos64 t a) ltac:(lia)).
    rewrite (@table_wAt_pos64 t a Dom); reflexivity.
Qed.
Theorem seq_word_alias t base input n pins np out hdrf ctlf hw m a i value :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> dom64 t a=true ->
  nth_error (AguaL.words (seqMem0 m out hdrf ctlf hw) a) i=Some value ->
  exists old,dom64 t old=true /\ nth_error (AguaL.words m old) i=Some value /\
    arrayAddress (seqLayout t base out hdrf ctlf hw) (pos64 t a)=arrayAddress (abiLayout t base input n pins np) (pos64 t old).
Proof.
  intros Check Params Dom At; destruct (@abi_table_checked t Check) as [NB _].
  pose proof (@table_pos64_bounds t a Dom) as [Low High].
  rewrite seq_word_address by exact Low; rewrite (@table_wAt_pos64 t a Dom).
  cbn [seqMem0 AguaL.words] in At; destruct (seqEmpty out ctlf a); [destruct i; discriminate|].
  destruct (AguaL.tierEq a (AguaL.tier0 hdrf)).
  - pose proof (proj1 (seq_params_spec t out hdrf ctlf hw Params)) as Out.
    pose proof (@table_pos64_bounds t (AguaL.tier0 out) Out) as [OutLow OutHigh].
    exists (AguaL.tier0 out); split; [exact Out|split].
    + exact (proj1 (firstn_lookup _ hw i value At)).
    + rewrite abi_layout_word_address by lia; unfold abiOff,abiSlot64.
      rewrite (@table_wAt_pos64 t (AguaL.tier0 out) Out),(proj1 (seq_params_tbl t out hdrf ctlf hw Params)); reflexivity.
  - exists a; split; [exact Dom|split; [exact At|]].
    rewrite abi_layout_word_address by lia; reflexivity.
Qed.
Print Assumptions seq_word_alias.
End AguaLAbiSequentialHeapShape.
