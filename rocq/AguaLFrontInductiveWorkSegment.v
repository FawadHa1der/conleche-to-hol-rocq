(** A concrete allocated workspace segment records its exact header,
    unwrapped base and every physically stored word in source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkSegment.
Definition WorkSegment m array base values:=
 0<U base/\U base-1+Z.of_nat(List.length values)=U(readWord m(tier0 array)(W 0))/\
 forall index value,nth_error values index=Some value->readWord m(tier0 array)(add base(W(Z.of_nat index)))=value.
Local Opaque U W add.
Lemma work_segment_empty m array base:
 U base=U(readWord m(tier0 array)(W 0))+1->WorkSegment m array base[].
Proof.
 intro Base;split;[pose proof(U_range(readWord m(tier0 array)(W 0)));lia|split;[cbn[List.length];lia|]].
 intros index value Read;destruct index;discriminate.
Qed.
Theorem work_segment_address m array base values index:
 WorkReady m array->WorkSegment m array base values->(index<List.length values)%nat->
 U(add base(W(Z.of_nat index)))=U base+Z.of_nat index/\
 0<U(add base(W(Z.of_nat index)))<=U(readWord m(tier0 array)(W 0)).
Proof.
 intros[Small Ready][Positive[Header Values]]Inside;unfold WorkSmall in Small.
 assert(Index:0<=Z.of_nat index<wordModulus)by lia.
 assert(Address:U(add base(W(Z.of_nat index)))=U base+Z.of_nat index).
 { rewrite add_unsigned,U_W,(Z.mod_small(Z.of_nat index)wordModulus)by exact Index;apply Z.mod_small;lia. }
 rewrite Address;split;[reflexivity|lia].
Qed.
End AguaLFrontInductiveWorkSegment.
Print Assumptions AguaLFrontInductiveWorkSegment.work_segment_address.
