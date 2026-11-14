(** Whole member-prefix scan: actual finite-word iteration and natural source
    iteration agree for every fuel, then their terminating results coincide. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyWords AguaLFrontMemberCode AguaLFrontMemberTotal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberStep Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyWords AguaLFrontMemberCode AguaLFrontMemberTotal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberLoop.
Local Opaque word byte U W B UB add sub eqb.
Lemma source_member_more b i want next want' : sourceMemberNext b i want=SourceMore next want' ->
 next=Datatypes.S i /\ (i<List.length b)%nat /\ (want'=want \/ want'=1%nat).
Proof.
 unfold sourceMemberNext;destruct(Nat.ltb i(List.length b))eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i)),(Nat.eqb(ScanCursor.byteAt b i)125),
 (Nat.eqb(ScanCursor.byteAt b i)44),(negb(Nat.eqb want 0)),(Nat.eqb(ScanCursor.byteAt b i)34);
 intro Step;try discriminate;inversion Step;subst;auto.
Qed.
Theorem member_fuel_source fuel m index want : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 memberFuel fuel m index want=option_map encodeMember
 (sourceMemberFuel fuel(frontInput m)(Z.to_nat(U index))(Z.to_nat(U want))).
Proof.
 intro Size;revert index want;induction fuel as[|fuel IH];intros index want;[reflexivity|].
 cbn [memberFuel sourceMemberFuel];rewrite member_next_source by exact Size.
 destruct(sourceMemberNext(frontInput m)(Z.to_nat(U index))(Z.to_nat(U want)))as[values|next want']eqn:Step;
 [reflexivity|].
 cbn [encodeMemberStep];rewrite IH.
 destruct(source_member_more _ _ _ _ _ Step)as[Next [Inside Want]].
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 assert(NextRange:0<=Z.of_nat next<wordModulus)by(subst next;lia).
 assert(WantRange:0<=Z.of_nat want'<wordModulus).
 { destruct Want as[Same|Same];subst want';pose proof(U_range want);unfold wordModulus in *;lia. }
 rewrite !word_natural_constant by assumption;rewrite !Nat2Z.id;reflexivity.
Qed.
Definition sourceMemberValue b i want := match sourceMemberFuel(Datatypes.S(List.length b))b i want with
 | Some values=>values | None=>sourceMemberError end.
Theorem member_value_source m index want : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 nextMemberValue m index want=encodeMember(sourceMemberValue(frontInput m)(Z.to_nat(U index))(Z.to_nat(U want))).
Proof.
 intro Size;unfold nextMemberValue;rewrite member_fuel_source by exact Size.
 unfold sourceMemberValue;assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite Length;destruct(sourceMemberFuel(Datatypes.S(List.length(bytes m 243)))(frontInput m)
 (Z.to_nat(U index))(Z.to_nat(U want)));reflexivity.
Qed.
Theorem source_member_terminates m index want : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 exists values,sourceMemberFuel(Datatypes.S(List.length(frontInput m)))(frontInput m)
 (Z.to_nat(U index))(Z.to_nat(U want))=Some values.
Proof.
 intro Size;destruct(member_fuel_complete(Datatypes.S(List.length(bytes m 243)))m index want Size ltac:(lia))as[values Run].
 rewrite member_fuel_source in Run by exact Size.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite Length;destruct(sourceMemberFuel(Datatypes.S(List.length(bytes m 243)))(frontInput m)
 (Z.to_nat(U index))(Z.to_nat(U want)));[eauto|discriminate].
Qed.
Print Assumptions member_value_source.
End AguaLFrontSourceMemberLoop.
