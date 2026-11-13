(** Indexed scan results retain the upstream error position. The direct
    boolean scanner agrees on both outcomes with the list-byte parser. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorLiteral.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorResult.
Inductive Result(A:Type):Type:=Success(value:A)(position:nat)|Failure(tag:ErrTag)(position:nat).
Arguments Success{A} _ _.
Arguments Failure{A} _ _.
Definition erase{A}(b:Bytes)(r:Result A):NRes A:=match r with
  |Success value position=>ok value(skipn position b)
  |Failure tag position=>err tag(skipn position b)end.
Definition scanBool(b:Bytes)(i:nat):Result bool:=
  if ScanCursorLiteral.matchLit b i(bytes "true")0 then Success true(i+4)
  else if ScanCursorLiteral.matchLit b i(bytes "false")0 then Success false(i+5)
  else Failure expectedBool i.
Theorem scanBool_refines:forall b i,erase b(scanBool b i)=Scan.naiveBool(skipn i b).
Proof.
  intros b i;unfold scanBool,Scan.naiveBool,Scan.naiveLit.
  destruct(ScanCursorLiteral.matchLit b i(bytes "true")0)eqn:ht.
  - apply ScanCursorLiteral.matchLit_success in ht.
    change(Scan.stripBytes(bytes "true")(skipn i b)=Some(skipn(i+4)b))in ht.
    rewrite ht;reflexivity.
  - apply ScanCursorLiteral.matchLit_failure in ht;cbn[skipn]in ht;rewrite ht.
    destruct(ScanCursorLiteral.matchLit b i(bytes "false")0)eqn:hf.
    + apply ScanCursorLiteral.matchLit_success in hf.
      change(Scan.stripBytes(bytes "false")(skipn i b)=Some(skipn(i+5)b))in hf.
      rewrite hf;reflexivity.
    + apply ScanCursorLiteral.matchLit_failure in hf;cbn[skipn]in hf;rewrite hf;reflexivity.
Qed.
Lemma strip_length:forall prefix input rest,Scan.stripBytes prefix input=Some rest->List.length prefix<=List.length input.
Proof.
  induction prefix as[|x prefix ih];intros input rest run;[cbn;lia|].
  destruct input as[|y input];[discriminate|];cbn[Scan.stripBytes]in run.
  destruct(Nat.eqb x y);[specialize(ih input rest run);cbn;lia|discriminate].
Qed.
Theorem scanBool_bounds:forall b i value next,scanBool b i=Success value next->i<next/\next<=List.length b.
Proof.
  intros b i value next run;unfold scanBool in run.
  destruct(ScanCursorLiteral.matchLit b i(bytes "true")0)eqn:ht.
  - inversion run;subst;apply ScanCursorLiteral.matchLit_success in ht.
    pose proof(strip_length _ _ _ ht)as bound;cbn[skipn bytes List.length]in bound.
    rewrite length_skipn in bound;lia.
  - destruct(ScanCursorLiteral.matchLit b i(bytes "false")0)eqn:hf;[|discriminate].
    inversion run;subst;apply ScanCursorLiteral.matchLit_success in hf.
    pose proof(strip_length _ _ _ hf)as bound;cbn[skipn bytes List.length]in bound.
    rewrite length_skipn in bound;lia.
Qed.
Theorem scanBool_error_position:forall b i tag position,scanBool b i=Failure tag position->tag=expectedBool/\position=i.
Proof.
  intros b i tag position run;unfold scanBool in run.
  destruct(ScanCursorLiteral.matchLit b i(bytes "true")0);[discriminate|].
  destruct(ScanCursorLiteral.matchLit b i(bytes "false")0);[discriminate|].
  inversion run;auto.
Qed.
Theorem scanBool_no_wrap:forall width b i value next,List.length b<width->scanBool b i=Success value next->next<width.
Proof. intros width b i value next size run;pose proof(scanBool_bounds b i value next run);lia. Qed.
End ScanCursorResult.
Print Assumptions ScanCursorResult.scanBool_refines.
Print Assumptions ScanCursorResult.scanBool_error_position.
Print Assumptions ScanCursorResult.scanBool_no_wrap.
