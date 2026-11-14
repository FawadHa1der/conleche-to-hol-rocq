(** Fast.newlineFrom with the actual indexed bound test, byte equality,
    short-circuit disjunction and wrapping USize increment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanFastNewline.
Fixpoint loop(width fuel:nat)(b:Bytes)(i:nat):bool:=match fuel with
 |0=>false|S fuel=>if i<?length b then
 (ScanCursor.byteAt b i=?10)||loop width fuel b((i+1)mod width)else false end.
Definition newlineFrom width b i:=loop width(length b-i)b i.
Theorem loop_refines:forall fuel width b i,length b<width->length b-i<=fuel->
 loop width fuel b i=existsb(Nat.eqb 10)(skipn i b).
Proof.
 induction fuel as[|fuel ih];intros width b i size enough.
 - cbn[loop];rewrite ScanCursor.suffix_end by lia;reflexivity.
 - cbn[loop];destruct(i<?length b)eqn:inside.
   + apply Nat.ltb_lt in inside;rewrite ScanCursor.suffix_cons by assumption.
     cbn[existsb];rewrite(Nat.eqb_sym 10(ScanCursor.byteAt b i)).
     rewrite Nat.mod_small by lia;rewrite Nat.add_1_r.
     rewrite ih by lia;reflexivity.
   + apply Nat.ltb_ge in inside;rewrite ScanCursor.suffix_end by assumption;reflexivity.
Qed.
Theorem refines:forall width b i,length b<width->
 newlineFrom width b i=existsb(Nat.eqb 10)(skipn i b).
Proof. intros;apply loop_refines;auto. Qed.
Theorem source:forall width b i,length b<width->
 newlineFrom width b i=if i<?length b then
 (ScanCursor.byteAt b i=?10)||newlineFrom width b((i+1)mod width)else false.
Proof.
 intros width b i size;rewrite refines by assumption;destruct(i<?length b)eqn:inside.
 - apply Nat.ltb_lt in inside;rewrite ScanCursor.suffix_cons by assumption;cbn[existsb].
   rewrite Nat.eqb_sym,Nat.mod_small by lia;rewrite Nat.add_1_r,refines by assumption;reflexivity.
 - apply Nat.ltb_ge in inside;rewrite ScanCursor.suffix_end by assumption;reflexivity.
Qed.
Theorem found:forall width b i,length b<width->(newlineFrom width b i=true<->In 10(skipn i b)).
Proof.
 intros;rewrite refines by assumption;rewrite existsb_exists;split.
 - intros[c[member equal]];apply Nat.eqb_eq in equal;subst;assumption.
 - intro member;exists 10;split;[exact member|reflexivity].
Qed.
End ScanFastNewline.
Print Assumptions ScanFastNewline.source.
