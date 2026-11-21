(** Exact physical append extends an allocated segment by one source word;
    every preceding word is retained using the allocator's prefix theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkSegmentAppend.
Local Opaque U W add.
Theorem work_segment_append m final array base values fresh value:
 WorkReady m array->WorkSegment m array base values->
 U fresh=U(readWord m(tier0 array)(W 0))+1->
 U(readWord final(tier0 array)(W 0))=U fresh->
 readWord final(tier0 array)fresh=value->
 WorkPrefix m final array(readWord m(tier0 array)(W 0))->WorkSegment final array base(values++[value]).
Proof.
 intros Ready Segment Fresh Header Value Prefix;pose proof Segment as[Positive[Count Rows]].
 split;[exact Positive|split].
 - rewrite length_app;cbn[List.length];rewrite Nat2Z.inj_add,Header,Fresh;lia.
 - intros index v Read.
   destruct(Nat.lt_ge_cases index(List.length values))as[Before|After].
   + rewrite nth_error_app1 in Read by exact Before.
     rewrite Prefix;[apply Rows;exact Read|apply(proj2(work_segment_address m array base values index Ready Segment Before))].
   + rewrite nth_error_app2 in Read by exact After.
     destruct(index-List.length values)%nat eqn:Difference;[|destruct n;discriminate].
     cbn[nth_error]in Read;injection Read as Same;subst v.
     assert(Index:index=List.length values)by lia;subst index.
     assert(End:add base(W(Z.of_nat(List.length values)))=fresh).
     { apply U_injective;rewrite add_unsigned,U_W.
       assert(Length:0<=Z.of_nat(List.length values)<wordModulus)by(pose proof(U_range fresh);lia).
       rewrite(Z.mod_small(Z.of_nat(List.length values))wordModulus)by exact Length;rewrite Z.mod_small;pose proof(U_range fresh);lia. }
     rewrite End;exact Value.
Qed.
End AguaLFrontInductiveWorkSegmentAppend.
Print Assumptions AguaLFrontInductiveWorkSegmentAppend.work_segment_append.
