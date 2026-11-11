(** Every live phase-B byte lies in its old phase-A word slot. Header
    relocation is a prefix of the old output slot; other live words keep
    their addresses. This establishes physical inclusion, not execution. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLBceFacts AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiSequential AguaLAbiSequentialFacts AguaLAbiSequentialIndex.
Import AguaLBceFacts AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiSequential AguaLAbiSequentialFacts AguaLAbiSequentialIndex.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialEmbedding.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Lemma seq_live_array t base out hdrf ctlf hw p x : InArray (seqLayout t base out hdrf ctlf hw) p x ->
  nb t<=p /\ seqEmpty out ctlf (wAt t p)=false.
Proof.
  intro At; destruct (Nat.lt_ge_cases p (nb t)) as [Byte|Word].
  - exfalso; eapply seq_byte_empty; eassumption.
  - split; [exact Word|]. unfold InArray in At.
    rewrite seq_word_address,seq_word_size in At by exact Word.
    destruct (seqEmpty out ctlf (wAt t p)) eqn:Empty; [lia|reflexivity].
Qed.
Theorem seq_array_embedding t base out hdrf ctlf hw p x : abiTabOk t=true ->
  seqParamsOk t out hdrf ctlf hw=true -> p<nb t+nw t ->
  InArray (seqLayout t base out hdrf ctlf hw) p x ->
  InArray (abiLayout t base 0 0 0 0) (seqSourceIndex t out hdrf p) x.
Proof.
  intros Check Params Bound At.
  destruct (seq_live_array t base out hdrf ctlf hw p x At) as [Lower Empty].
  destruct (@abi_table_checked t Check) as [NB _].
  destruct (seq_params_spec t out hdrf ctlf hw Params) as [Out [Hdr [NotOut [NotCtl Words]]]].
  destruct (seq_params_tbl t out hdrf ctlf hw Params) as [OutTbl _].
  pose proof (@table_pos64_bounds t (AguaL.tier0 out) Out) as [OutLow OutHigh].
  unfold InArray in At |- *.
  change (arrayAddress (seqLayout t base out hdrf ctlf hw) p<=x /\
    x<arrayAddress (seqLayout t base out hdrf ctlf hw) p+width t p*arraySize (seqLayout t base out hdrf ctlf hw) p) in At.
  rewrite seq_word_address,seq_word_size in At by exact Lower.
  rewrite Empty,word_width in At by exact Lower.
  unfold seqSourceIndex; destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)) eqn:Header.
  - try rewrite Header in At.
    change (arrayAddress (abiLayout t base 0 0 0 0) (pos64 t (AguaL.tier0 out))<=x /\
      x<arrayAddress (abiLayout t base 0 0 0 0) (pos64 t (AguaL.tier0 out))+
      width t (pos64 t (AguaL.tier0 out))*arraySize (abiLayout t base 0 0 0 0) (pos64 t (AguaL.tier0 out))).
    rewrite abi_layout_word_address,abi_layout_word_size by lia; rewrite word_width by exact OutLow.
    unfold abiOff,abiSz; rewrite (@table_wAt_pos64 t (AguaL.tier0 out) Out),OutTbl.
    unfold abiSlot64 in At; lia.
  - try rewrite Header in At.
    change (arrayAddress (abiLayout t base 0 0 0 0) p<=x /\
      x<arrayAddress (abiLayout t base 0 0 0 0) p+width t p*arraySize (abiLayout t base 0 0 0 0) p).
    rewrite abi_layout_word_address,abi_layout_word_size by lia; rewrite word_width by exact Lower; exact At.
Qed.
Print Assumptions seq_array_embedding.
End AguaLAbiSequentialEmbedding.
