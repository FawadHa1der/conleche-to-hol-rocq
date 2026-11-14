(** The consumed-cursor invariant preserves the natural element count
    through every transition and establishes full finite-word simulation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontNatListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListStep Scan ScanCursor ScanCursorNumber ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontNatListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNatListLoop.
Lemma list_source_more b i count want next count' want':(count<=i)%nat ->
 listSourceNext b i count want=ListMore next count' want' ->
 (i<next<=List.length b /\ count'<=next)%nat.
Proof.
 intros Count Step;unfold listSourceNext in Step.
 destruct(Nat.ltb i(List.length b))eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[inversion Step;subst;lia|].
 destruct(Nat.eqb(ScanCursor.byteAt b i)93);[discriminate|].
 destruct(Nat.eqb(ScanCursor.byteAt b i)44).
 - destruct want;[discriminate|inversion Step;subst;lia].
 - destruct(Scan.isDigit(ScanCursor.byteAt b i));[|discriminate];destruct want;cbn[negb]in Step;[|discriminate].
   destruct(Nat.eqb(ScanCursorNumber.numEnd b i)i)eqn:Empty;[discriminate|].
   apply Nat.eqb_neq in Empty;pose proof(ScanCursorNatList.number_bounds b i Inside Empty).
   destruct(Nat.ltb i(ScanCursorNumber.numEnd b i));[inversion Step;subst;lia|discriminate].
Qed.
Theorem nat_list_fuel_source fuel m i count want:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->(count<=i)%nat ->
 natListFuel fuel m(W(Z.of_nat i))(W(Z.of_nat count))(wantWord want)=
 option_map encodeListWords(listSourceFuel fuel(frontInput m)i count want).
Proof.
 intro Size;revert i count want;induction fuel as[|fuel IH];intros i count want Index Count;[reflexivity|].
 cbn[natListFuel listSourceFuel];rewrite nat_list_next_source by assumption.
 destruct(listSourceNext(frontInput m)i count want)as[values|next count' want']eqn:Step;[reflexivity|].
 cbn[encodeListStep];apply IH.
 - destruct(list_source_more _ _ _ _ _ _ _ Count Step)as[Progress Bound].
   assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map);lia.
 - exact(proj2(list_source_more _ _ _ _ _ _ _ Count Step)).
Qed.
End AguaLFrontSourceNatListLoop.
Print Assumptions AguaLFrontSourceNatListLoop.nat_list_fuel_source.
