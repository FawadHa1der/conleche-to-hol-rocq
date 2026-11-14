(** Source skipWs loop with its wrapping USize increment retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorSkipWord.
Fixpoint skipFuel(width fuel:nat)(p:nat->bool)(b:Bytes)(i:nat):nat:=match fuel with
 |0=>i|S fuel=>if i<?length b then if p(ScanCursor.byteAt b i)then
 skipFuel width fuel p b((i+1)mod width)else i else i end.
Definition skip width p b i:=skipFuel width(length b-i)p b i.
Definition skipWs width:=skip width Scan.isWs.
Theorem skipFuel_refines:forall fuel width p b i,length b<width->
 skipFuel width fuel p b i=ScanCursor.skipFuel fuel p b i.
Proof.
 induction fuel as[|fuel ih];intros width p b i size;[reflexivity|].
 cbn[skipFuel ScanCursor.skipFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside;rewrite(Nat.mod_small(i+1)width)by lia;rewrite Nat.add_1_r.
 destruct(p(ScanCursor.byteAt b i));[apply ih;assumption|reflexivity].
Qed.
Theorem refines:forall width p b i,length b<width->skip width p b i=ScanCursor.skip p b i.
Proof. intros;apply skipFuel_refines;assumption. Qed.
Theorem suffix:forall width p b i,length b<width->
 skipn(skip width p b i)b=Scan.dropWhile p(skipn i b).
Proof. intros;rewrite refines by assumption;apply ScanCursor.skip_suffix. Qed.
End ScanCursorSkipWord.
Print Assumptions ScanCursorSkipWord.refines.
