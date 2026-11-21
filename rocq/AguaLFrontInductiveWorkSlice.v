(** Earlier workspace vectors remain readable after later allocations.
    The slice relation allows the physical allocation header to grow. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkSlice.
Definition WorkSlice m array base values:=
 0<U base/\U base-1+Z.of_nat(List.length values)<=U(readWord m(tier0 array)(W 0))/\
 forall index value,nth_error values index=Some value->readWord m(tier0 array)(add base(W(Z.of_nat index)))=value.
Local Opaque U W add.
Lemma work_segment_slice m array base values:WorkSegment m array base values->WorkSlice m array base values.
Proof. intros[Positive[Header Values]];split;[exact Positive|split;[lia|exact Values]]. Qed.
Theorem work_slice_address m array base values index:
 WorkReady m array->WorkSlice m array base values->(index<List.length values)%nat->
 U(add base(W(Z.of_nat index)))=U base+Z.of_nat index/\
 0<U(add base(W(Z.of_nat index)))<=U(readWord m(tier0 array)(W 0)).
Proof.
 intros[Small Ready][Positive[Header Values]]Inside;unfold WorkSmall in Small.
 assert(Index:0<=Z.of_nat index<wordModulus)by lia.
 assert(Address:U(add base(W(Z.of_nat index)))=U base+Z.of_nat index).
 { rewrite add_unsigned,U_W,(Z.mod_small(Z.of_nat index)wordModulus)by exact Index;apply Z.mod_small;lia. }
 rewrite Address;split;[reflexivity|lia].
Qed.
Theorem work_slice_retained m final array base values:
 WorkReady m array->WorkSlice m array base values->
 U(readWord m(tier0 array)(W 0))<=U(readWord final(tier0 array)(W 0))->
 WorkPrefix m final array(readWord m(tier0 array)(W 0))->WorkSlice final array base values.
Proof.
 intros Ready Slice Monotone Prefix;pose proof Slice as[Positive[Header Values]].
 split;[exact Positive|split;[lia|]].
 intros index value Found;rewrite Prefix;[apply Values;exact Found|].
 assert(Inside:(index<List.length values)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 exact(proj2(work_slice_address m array base values index Ready Slice Inside)).
Qed.
End AguaLFrontInductiveWorkSlice.
Print Assumptions AguaLFrontInductiveWorkSlice.work_slice_retained.
