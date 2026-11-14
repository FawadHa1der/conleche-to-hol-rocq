(** Totality and fuel independence of the actual numeric payload model.
    The scalar loop reaches its word endpoint without wrapping; packed paths
    and the distinguished long-number sentinel are preserved exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatScalar AguaLFrontReadNatExecution.
Import ListNotations X64Words AguaL AguaLFrontReadNatScalar AguaLFrontReadNatExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatTotal.
Local Opaque word byte U W add sub decimalStep.
Lemma scalar_increment index ending:U index<U ending ->U(add index(W 1))=U index+1.
Proof.
 intro Before;rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;
 pose proof(U_range index);pose proof(U_range ending);lia.
Qed.
Theorem read_scalar_complete fuel m index ending acc:
 (Z.to_nat(U ending-U index)<fuel)%nat ->exists value,readScalar fuel m index ending acc=Some value.
Proof.
 revert index acc;induction fuel as[|fuel IH];intros index acc Enough;[lia|].
 cbn[readScalar];destruct(U ending<=?U index)eqn:Done;[eauto|].
 apply Z.leb_gt in Done;apply IH;rewrite(scalar_increment index ending Done).
 assert(Difference:Z.of_nat(Z.to_nat(U ending-U index))=U ending-U index)by(rewrite Z2Nat.id;lia).
 assert(Next:Z.of_nat(Z.to_nat(U ending-(U index+1)))=U ending-(U index+1))by(rewrite Z2Nat.id;lia).
 lia.
Qed.
Theorem read_scalar_unique fuel fuel' m index ending acc value value':
 readScalar fuel m index ending acc=Some value ->readScalar fuel' m index ending acc=Some value' ->value=value'.
Proof.
 revert fuel' index acc;induction fuel as[|fuel IH];intros[|fuel']index acc Run Other;try discriminate.
 cbn[readScalar]in Run,Other;destruct(U ending<=?U index);[congruence|eapply IH;eassumption].
Qed.
Theorem read_nat_complete fuel m index ending:
 (Z.to_nat(U ending-U index)<fuel)%nat ->exists value,readNatModel fuel m index ending=Some value.
Proof.
 intro Enough;unfold readNatModel.
 destruct(U(add index(W 18))<?U ending);[eauto|].
 destruct((U(W 8)<=?U ending)&&(U ending<=?U(len8 m 243)));[|apply read_scalar_complete;exact Enough].
 destruct(U(sub(sub ending index)(W 1))<?U(W 8));[eauto|].
 destruct((U(sub(sub ending index)(W 1))<?U(W 16))&&(U(W 16)<=?U ending));[eauto|].
 apply read_scalar_complete;exact Enough.
Qed.
Theorem read_nat_unique fuel fuel' m index ending value value':
 readNatModel fuel m index ending=Some value ->readNatModel fuel' m index ending=Some value' ->value=value'.
Proof.
 unfold readNatModel.
 destruct(U(add index(W 18))<?U ending);[congruence|].
 destruct((U(W 8)<=?U ending)&&(U ending<=?U(len8 m 243)));
 [|apply read_scalar_unique].
 destruct(U(sub(sub ending index)(W 1))<?U(W 8));[congruence|].
 destruct((U(sub(sub ending index)(W 1))<?U(W 16))&&(U(W 16)<=?U ending));[congruence|].
 apply read_scalar_unique.
Qed.
End AguaLFrontReadNatTotal.
Print Assumptions AguaLFrontReadNatTotal.read_nat_complete.
Print Assumptions AguaLFrontReadNatTotal.read_nat_unique.
