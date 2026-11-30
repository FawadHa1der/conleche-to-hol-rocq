(** Each actual constructor-pointer write stays within its allocated output
    block, preserves the header and all earlier allocations, and extends the
    exact source-ordered written prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveVectorOwnership.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveVectorOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderMemory.
Definition OrderPrefix m base values:=forall index value,nth_error values index=Some value->
 readWord m(tier0 71)(add base(W(Z.of_nat index)))=value.
Local Opaque U W add.
Theorem order_write_frame m output capacity index value:
 VectorOwned m output capacity->(index<capacity)%nat->
 let address:=add output(W(Z.of_nat index))in let final:=set64 m(tier0 71)address value in
 VectorOwned final output capacity/\readWord final(tier0 71)(W 0)=readWord m(tier0 71)(W 0)/\
 readWord final(tier0 71)address=value/\WordStoreFrame[71]%nat m final/\
 forall oldtop,U oldtop<U output->WorkPrefix m final 71 oldtop.
Proof.
 intros[CountBound[Ready Block]]Index address final.
 assert(Offset:U(W(Z.of_nat index))<U(W(Z.of_nat capacity))).
 { rewrite !U_W,!Z.mod_small by lia;lia. }
 destruct(work_block_address m 71 output(W(Z.of_nat capacity))(W(Z.of_nat index))Ready Block Offset)as[Address[Position Bound]].
 assert(Header:readWord final(tier0 71)(W 0)=readWord m(tier0 71)(W 0)).
 { unfold final,address;apply read_word_set64_index;intro Same;apply(f_equal U)in Same;change(U(W 0))with 0 in Same;lia. }
 assert(Ready':WorkReady final 71).
 { destruct Ready as[Small Top];split;[unfold WorkSmall,final;rewrite size_set64;exact Small|rewrite Header;unfold final;rewrite size_set64;exact Top]. }
 split;[split;[exact CountBound|split;[exact Ready'|unfold WorkBlock;rewrite Header;exact Block]]|split;[exact Header|split;[apply read_word_here;exact Bound|split;[apply word_store_write;left;reflexivity|]]]].
 intros oldtop Before i Inside;unfold final,address;apply read_word_set64_index;intro Same;apply(f_equal U)in Same.
 pose proof(U_range(W(Z.of_nat index)));rewrite Address in Same;lia.
Qed.
Theorem order_prefix_append m output capacity values value:
 VectorOwned m output capacity->OrderPrefix m output values->(List.length values<capacity)%nat->
 OrderPrefix(set64 m(tier0 71)(add output(W(Z.of_nat(List.length values))))value)output(values++[value]).
Proof.
 intros Owned Prefix Room index found Read;destruct Owned as[CountBound[Ready Block]].
 destruct(Nat.lt_ge_cases index(List.length values))as[Before|After].
 - rewrite nth_error_app1 in Read by exact Before.
   rewrite read_word_set64_index;[apply Prefix;exact Read|].
   eapply work_block_fields_distinct;[exact Ready|exact Block| | |].
   + rewrite !U_W,!Z.mod_small by lia;lia.
   + rewrite !U_W,!Z.mod_small by lia;lia.
   + intro Same;apply(f_equal U)in Same;rewrite !U_W,!Z.mod_small in Same by lia;lia.
 - rewrite nth_error_app2 in Read by exact After.
   destruct(index-List.length values)%nat eqn:Difference;[|destruct n;discriminate].
   cbn[nth_error]in Read;injection Read as <-;assert(Index:index=List.length values)by lia;subst index.
   apply read_word_here;apply(proj2(proj2(work_block_address m 71 output(W(Z.of_nat capacity))(W(Z.of_nat(List.length values)))Ready Block ltac:(rewrite !U_W,!Z.mod_small by lia;lia)))).
Qed.
End AguaLFrontInductiveOrderMemory.
Print Assumptions AguaLFrontInductiveOrderMemory.order_prefix_append.
