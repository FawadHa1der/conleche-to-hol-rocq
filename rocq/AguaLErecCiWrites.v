(** Source-only draft outside the frozen enclosing-call packet. Recover all
    eight record fields from the actual suffix, including the three-way hint
    branch. DECL reads are transported across EREC stores only by array
    separation; their physical success still comes from actual execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLFrontIdGet.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLErecCiCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLDlpCopy AguaLErecCiCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecCiWrites.
Definition declWord m index offset := readWord m(tier0 67)(add(W offset)(mul(W 8)index)).
Definition hintCode hint := if X64Words.eqb hint(W 1)then W 1 else
 if X64Words.eqb hint(W 2)then W 0 else W 2.
Definition ciMemory m pointer index kind slice amount :=
 set64(set64(set64(set64(set64(set64(set64(set64 m(tier0 136)pointer kind)
  (tier0 136)(add pointer(W 1))(mask32(declWord m index 2)))
  (tier0 136)(add pointer(W 2))slice)
  (tier0 136)(add pointer(W 3))amount)
  (tier0 136)(add pointer(W 4))(mask32(declWord m index 5)))
  (tier0 136)(add pointer(W 5))(mask32(declWord m index 6)))
  (tier0 136)(add pointer(W 6))(hintCode(declWord m index 7)))
  (tier0 136)(add pointer(W 7))(declWord m index 8).
Local Opaque U W add mul readWord set64 ld64 bound.
Theorem execution p interpreter s index kind slice amount pointer signal final :
 locals s 0%nat=index->locals s 1%nat=kind->locals s 3%nat=amount->
 locals s 4%nat=slice->locals s 6%nat=pointer->
 step p interpreter ciWrites s=Ok(signal,final)->
 signal=Returned[pointer]/\heap final=ciMemory(heap s)pointer index kind slice amount.
Proof.
 intros Index Kind Amount Slice Pointer Run.
 repeat first[
  progress cbn[ciWrites ciHint recordAddress ciLoad declAddress step evalC evalE evalCmp
   evalArgs evalBin bind heap locals setHeap setLoc Nat.eqb]in Run
 |progress rewrite ?Index,?Kind,?Amount,?Slice,?Pointer in Run
 |match type of Run with
  |context[ld64 ?memory ?array ?address]=>
   let value:=fresh "value" in let error:=fresh "error" in let Load:=fresh "Load" in let Read:=fresh "Read" in
   destruct(ld64 memory array address)as[value|error]eqn:Load;
   cbn[bind]in Run;[pose proof(front_id_ld64 memory array address value Load)as Read;
    repeat rewrite read_word_set64_other in Read by discriminate;subst value|discriminate]
  end
 |match type of Run with
  |context[bound ?address ?pool]=>
   let Bound:=fresh "Bound" in destruct(bound address pool)eqn:Bound;cbn[bind]in Run;[|discriminate]
  end
 |match type of Run with
  |context[X64Words.eqb ?left ?right]=>
   let Hint:=fresh "Hint" in destruct(X64Words.eqb left right)eqn:Hint
  end].
 all:injection Run as Signal Final;subst signal final;split;[reflexivity|].
 all:unfold ciMemory,hintCode,declWord,mask32;cbn[heap setHeap].
 all:repeat match goal with
  |H:X64Words.eqb ?left ?right=_|-context[X64Words.eqb ?left ?right]=>rewrite H
  end;reflexivity.
Qed.
End AguaLErecCiWrites.
Print Assumptions AguaLErecCiWrites.execution.
