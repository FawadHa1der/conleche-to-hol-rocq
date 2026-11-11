(** Preserve the exact minimum-length and table-relative layout clauses.
    In particular, ctlf is only constrained when queried by the checked
    table; its upstream domain is not strengthened. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLBceFacts AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiSequential AguaLAbiSequentialFacts.
Import AguaLBceFacts AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiSequential AguaLAbiSequentialFacts.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialMinimum.
Theorem seq_array_minimum t base out hdrf ctlf hw a : abiTabOk t=true ->
  seqParamsOk t out hdrf ctlf hw=true -> dom64 t a=true ->
  min64 t a<=arraySize (seqLayout t base out hdrf ctlf hw) (pos64 t a).
Proof.
  intros Check Params Dom; pose proof (@table_pos64_bounds t a Dom) as [Low High].
  rewrite seq_word_size by exact Low; rewrite (@table_wAt_pos64 t a Dom).
  destruct (seq_params_min t out hdrf ctlf hw Params) as [Out [Ctl Hdr]].
  destruct (seqEmpty out ctlf a) eqn:Empty.
  - apply seq_empty_spec in Empty; destruct Empty as [Equal|Equal]; rewrite Equal; lia.
  - destruct (AguaL.tierEq a (AguaL.tier0 hdrf)) eqn:Header.
    + apply tierEq_eq in Header; rewrite Header; exact Hdr.
    + apply abi_size_minimum,Check.
Qed.
Theorem seq_array_relative t base out hdrf ctlf hw a offset : seqParamsOk t out hdrf ctlf hw=true ->
  dom64 t a=true -> tbl64 t a=Some offset ->
  arrayAddress (seqLayout t base out hdrf ctlf hw) (pos64 t a)=base+offset.
Proof.
  intros Params Dom Relative; pose proof (@table_pos64_bounds t a Dom) as [Low High].
  destruct (seq_tbl_other t out hdrf ctlf hw a offset Params Relative) as [Out [Hdr Ctl]].
  assert (Empty:seqEmpty out ctlf a=false) by (apply seq_empty_false; auto).
  assert (Header:AguaL.tierEq a (AguaL.tier0 hdrf)=false).
  { apply not_true_iff_false; intro Equal; apply Hdr,tierEq_eq,Equal. }
  rewrite seq_word_address by exact Low; rewrite (@table_wAt_pos64 t a Dom),Empty,Header.
  unfold abiOff; rewrite (@table_wAt_pos64 t a Dom),Relative; reflexivity.
Qed.
Print Assumptions seq_array_relative.
End AguaLAbiSequentialMinimum.
