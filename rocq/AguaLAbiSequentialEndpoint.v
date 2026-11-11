(** Nonwrapping endpoints for the exact phase-B layout, including empty
    arrays and the shortened output/header alias. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiSequential AguaLAbiSequentialFacts.
Import X64Words AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiSequential AguaLAbiSequentialFacts.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialEndpoint.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Theorem seq_array_endpoint t base out hdrf ctlf hw p : abiTabOk t=true ->
  seqParamsOk t out hdrf ctlf hw=true -> LayoutOk (abiLayout t base 0 0 0 0) -> p<nb t+nw t ->
  (Z.of_nat (arrayAddress (seqLayout t base out hdrf ctlf hw) p+
    width t p*arraySize (seqLayout t base out hdrf ctlf hw) p)<wordModulus)%Z.
Proof.
  intros Check Params Old Bound; destruct (@abi_table_checked t Check) as [NB _].
  destruct (Nat.lt_ge_cases p (nb t)) as [Byte|Word].
  - rewrite seq_byte_address,seq_byte_size by exact Byte; cbn; unfold wordModulus; lia.
  - rewrite seq_word_address,seq_word_size by exact Word.
    destruct (seqEmpty out ctlf (wAt t p)); [cbn; unfold wordModulus; lia|].
    rewrite word_width by exact Word.
    destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)).
    + destruct (seq_params_spec t out hdrf ctlf hw Params) as [Out [Hdr [NotOut [NotCtl Words]]]].
      pose proof (@table_pos64_bounds t (AguaL.tier0 out) Out) as [OutLow OutHigh].
      pose proof (@layout_array_end _ Old _ OutHigh) as End.
      change (Z.of_nat (arrayAddress (abiLayout t base 0 0 0 0) (pos64 t (AguaL.tier0 out))+
        width t (pos64 t (AguaL.tier0 out))*arraySize (abiLayout t base 0 0 0 0) (pos64 t (AguaL.tier0 out)))<wordModulus)%Z in End.
      rewrite abi_layout_word_address,abi_layout_word_size in End by lia; rewrite word_width in End by exact OutLow.
      unfold abiOff,abiSz in End; rewrite (@table_wAt_pos64 t (AguaL.tier0 out) Out),(proj1 (seq_params_tbl t out hdrf ctlf hw Params)) in End.
      unfold abiSlot64; lia.
    + pose proof (@layout_array_end _ Old _ Bound) as End.
      change (Z.of_nat (arrayAddress (abiLayout t base 0 0 0 0) p+
        width t p*arraySize (abiLayout t base 0 0 0 0) p)<wordModulus)%Z in End.
      rewrite abi_layout_word_address,abi_layout_word_size in End by lia; rewrite word_width in End by exact Word; exact End.
Qed.
Print Assumptions seq_array_endpoint.
End AguaLAbiSequentialEndpoint.
