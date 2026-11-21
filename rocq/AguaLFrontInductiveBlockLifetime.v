(** Parent field updates retain previously hydrated typed vectors through the
    actual nested allocation/prefix relation and unchanged pointer/count cells. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveBlockStored
 AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedTypeLifetime AguaLFrontInductiveNestedCtorLifetime AguaLFrontInductiveNestedRecLifetime.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveBlockStored
 AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedTypeLifetime AguaLFrontInductiveNestedCtorLifetime AguaLFrontInductiveNestedRecLifetime.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockLifetime.
Theorem block_vector_retained m final base pointer value:
 NestedPreserved m final base(W 6)->BlockVector m pointer value->U base+U(W 6)<=U pointer->
 U pointer-1+blockWidth value*Z.of_nat(blockLength value)<wordModulus->BlockVector final pointer value.
Proof.
 intros Preserved Vector Separate Span;destruct value;[exact I| | |].
 - eapply nested_ctor_vector_retained;[exact Preserved|exact Vector|exact Separate|exact Span].
 - eapply nested_rec_vector_retained;[exact Preserved|exact Vector|exact Separate|exact Span].
 - eapply nested_type_vector_retained;[exact Preserved|exact Vector|exact Separate|exact Span].
Qed.
Theorem block_value_transport m final base index value:
 NestedPreserved m final base(W 6)->
 readWord final(tier0 70)(add base(W(Z.of_nat(blockFieldOffset index))))=readWord m(tier0 70)(add base(W(Z.of_nat(blockFieldOffset index))))->
 readWord final(tier0 70)(add base(W(Z.of_nat(blockFieldOffset index+1))))=readWord m(tier0 70)(add base(W(Z.of_nat(blockFieldOffset index+1))))->
 BlockValueStored m base index value->BlockValueStored final base index value.
Proof.
 intros Preserved Pointer Count Stored;destruct value;[exact I| | |].
 all:destruct Stored as[pointer[Read[Length[Vector[Bound[Separate Span]]]]]];exists pointer;
 split;[rewrite Pointer;exact Read|split;[rewrite Count;exact Length|split;[|repeat split;assumption]]].
 all:eapply block_vector_retained;[exact Preserved|exact Vector|exact Separate|exact Span].
Qed.
End AguaLFrontInductiveBlockLifetime.
Print Assumptions AguaLFrontInductiveBlockLifetime.block_value_transport.
