(** Constructor ordering writes into its fresh output block. A fixed original
    memory snapshot protects every prior parsed record and mapped input vector
    throughout the nested loops. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveVectorOwnership AguaLFrontInductiveOrderMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveVectorOwnership AguaLFrontInductiveOrderMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderProtected.
Record OrderProtected original current output capacity:Prop:={
 order_output_owned:VectorOwned current output capacity;
 order_output_fresh:U output=U(readWord original(tier0 71)(W 0))+1;
 order_original_frame:WordStoreFrame[71]%nat original current;
 order_original_prefix:WorkPrefix original current 71(readWord original(tier0 71)(W 0))
}.
Local Opaque U W add.
Theorem order_protected_growth original current output capacity:
 OrderProtected original current output capacity->U(readWord original(tier0 71)(W 0))<=U(readWord current(tier0 71)(W 0)).
Proof.
 intros[[Bound[Ready[Positive Block]]]Fresh Frame Prefix];rewrite Fresh in Block;pose proof(U_range(W(Z.of_nat capacity)));lia.
Qed.
Theorem order_protected_write original current output capacity index value:
 OrderProtected original current output capacity->(index<capacity)%nat->
 OrderProtected original(set64 current(tier0 71)(add output(W(Z.of_nat index)))value)output capacity.
Proof.
 intros[Owned Fresh Frame Prefix]Inside.
 destruct(order_write_frame current output capacity index value Owned Inside)as[AfterOwned[Header[Stored[Write Outside]]]].
 constructor;[exact AfterOwned|exact Fresh|eapply word_store_trans;[exact Frame|exact Write]|].
 intros i Bound;rewrite(Outside(readWord original(tier0 71)(W 0))ltac:(lia)i Bound);apply Prefix;exact Bound.
Qed.
Theorem order_protected_allocated original current output capacity:
 Z.of_nat capacity<wordModulus->WorkReady current 71->
 U output=U(readWord original(tier0 71)(W 0))+1->
 U(readWord current(tier0 71)(W 0))=U(readWord original(tier0 71)(W 0))+U(W(Z.of_nat capacity))->
 WordStoreFrame[71]%nat original current->WorkPrefix original current 71(readWord original(tier0 71)(W 0))->
 OrderProtected original current output capacity.
Proof.
 intros CountBound Ready Fresh Header Frame Prefix;constructor;try assumption.
 split;[exact CountBound|split;[exact Ready|eapply work_block_allocated;[exact Fresh|exact Header]]].
Qed.
End AguaLFrontInductiveOrderProtected.
Print Assumptions AguaLFrontInductiveOrderProtected.order_protected_write.
