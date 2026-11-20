(** Exact first-two numeric payload invariant for rec_nat_list. The source
    accumulator is reversed, while the actual words retain the first two reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontRecNatCode AguaLFrontInputList
 AguaLFrontSourcePayloadNatural AguaLFrontSourceNatListWords.
Import ListNotations X64Words AguaL AguaLFrontRecNatCode AguaLFrontInputList
 AguaLFrontSourcePayloadNatural AguaLFrontSourceNatListWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecNatState.
Definition FirstTwo values a b:Prop:=match values with
 |[]=>True|x::[]=>NaturalValue a x|x::y::_=>NaturalValue a x /\ NaturalValue b y end.
Record RecSourceState m i acc s:Prop:={
 rec_source_heap:heap s=m;rec_source_cursor:locals s 0%nat=W(Z.of_nat i);
 rec_source_count:locals s 1%nat=W(Z.of_nat(List.length acc));
 rec_source_payload:FirstTwo(rev acc)(locals s 2%nat)(locals s 3%nat)}.
Lemma first_two_append values a b n v:FirstTwo values a b->NaturalValue v n->
 FirstTwo(values++[n])(if Nat.eqb(List.length values)0 then v else a)
 (if Nat.eqb(List.length values)1 then v else b).
Proof. destruct values as[|x[|y rest]];cbn[FirstTwo app List.length Nat.eqb];tauto. Qed.
Lemma rec_source_byte m i acc s byte:RecSourceState m i acc s->RecSourceState m i acc(setLoc s 4 byte).
Proof. intros[Heap Cursor Count Values];constructor;cbn[setLoc heap locals Nat.eqb];assumption. Qed.
Lemma rec_source_increment m i acc s:RecSourceState m i acc s->
 RecSourceState m(Datatypes.S i)acc(setLoc s 0(add(locals s 0%nat)(W 1))).
Proof. intros[Heap Cursor Count Values];constructor;cbn[setLoc heap locals Nat.eqb];try assumption;rewrite Cursor,natural_increment;reflexivity. Qed.
Lemma rec_source_saved m i acc s ending n value:
 RecSourceState m i acc s->Z.of_nat(List.length acc)<wordModulus->NaturalValue value n->
 RecSourceState m ending(n::acc)(recNatSaved(setLoc(setLoc s 5(W(Z.of_nat ending)))6 value)).
Proof.
 intros[Heap Cursor Count Values]Bound Number.
 unfold recNatSaved;cbn[setLoc locals Nat.eqb];rewrite Count.
 change(W 0)with(W(Z.of_nat 0));change(W 1)with(W(Z.of_nat 1)).
 rewrite !natural_words_eq by(unfold wordModulus in *;lia).
 pose proof(first_two_append(rev acc)(locals s 2%nat)(locals s 3%nat)n value Values Number)as Payload.
 rewrite rev_length in Payload.
 destruct(Nat.eqb(List.length acc)0);cbn[setLoc locals Nat.eqb];rewrite Count;
 rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:destruct(Nat.eqb(List.length acc)1);constructor;
 cbn[setLoc heap locals Nat.eqb List.length];try assumption;try reflexivity;
 first[rewrite Count,natural_increment;reflexivity|exact Payload].
Qed.
End AguaLFrontSourceRecNatState.
Print Assumptions AguaLFrontSourceRecNatState.rec_source_saved.
