(** Exact contents of the bytes already appended in the selected physical
    pool tier.  The append rule separates old-cell preservation from new-cell
    readback, so both bulk copies and UTF-8 stores use the same invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaHandleBitOps AguaLFrontInputList.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaHandleBitOps AguaLFrontInputList.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPoolWritten.
Definition PoolWritten m top (values:list word) := forall n,
  (n<List.length values)%nat ->
  readWord m(tierA 0(poolTier top))(W(U(poolIndex top)+Z.of_nat n))=nth n values(W 0).
Local Opaque word byte U W add sub poolTier poolIndex.
Lemma pool_written_nil m top : PoolWritten m top [].
Proof. intros n Bound;cbn in Bound;lia. Qed.
Theorem pool_written_append m final top old added :
  U(poolIndex top)+Z.of_nat(List.length old)+Z.of_nat(List.length added)<1099511627776 ->
  PoolWritten m top old ->
  (forall x,U x<U(poolIndex top)+Z.of_nat(List.length old) ->
    readWord final(tierA 0(poolTier top))x=readWord m(tierA 0(poolTier top))x) ->
  (forall x,U(poolIndex top)+Z.of_nat(List.length old)<=U x<
    U(poolIndex top)+Z.of_nat(List.length old)+Z.of_nat(List.length added) ->
    readWord final(tierA 0(poolTier top))x=
      getD(W 0)added(U x-(U(poolIndex top)+Z.of_nat(List.length old)))) ->
  PoolWritten final top(old++added).
Proof.
  intros Capacity Old Frame Written n Inside;rewrite app_length in Inside.
  assert(Index:U(W(U(poolIndex top)+Z.of_nat n))=U(poolIndex top)+Z.of_nat n).
  { apply word_constant_value;pose proof(pool_index_bound top);unfold wordModulus;lia. }
  destruct(lt_dec n(List.length old))as[Before|After].
  - rewrite Frame by(rewrite Index;lia);rewrite app_nth1 by exact Before;apply Old;exact Before.
  - rewrite Written by(rewrite Index;lia);rewrite Index,app_nth2 by lia.
    replace(U(poolIndex top)+Z.of_nat n-(U(poolIndex top)+Z.of_nat(List.length old)))
      with(Z.of_nat(n-List.length old))by(rewrite Nat2Z.inj_sub by lia;lia).
    apply getD_natural.
Qed.
Theorem pool_written_read m top values n :
  U(poolIndex top)+Z.of_nat(List.length values)<1099511627776 -> PoolWritten m top values ->
  (n<List.length values)%nat -> poolRead m(add top(W(Z.of_nat n)))=nth n values(W 0).
Proof.
  intros Capacity Written Inside.
  assert(N:U(W(Z.of_nat n))=Z.of_nat n).
  { apply word_constant_value;pose proof(pool_index_bound top);unfold wordModulus;lia. }
  rewrite pool_read_resolved by(rewrite N;lia).
  assert(Address:add(poolIndex top)(W(Z.of_nat n))=W(U(poolIndex top)+Z.of_nat n)).
  { apply U_injective;rewrite add_unsigned,N,U_W;reflexivity. }
  rewrite Address;apply Written;exact Inside.
Qed.
Print Assumptions pool_written_append.
Print Assumptions pool_written_read.
End AguaLFrontPoolWritten.
