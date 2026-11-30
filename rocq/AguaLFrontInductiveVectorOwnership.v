(** Mapped vectors retain an allocated range after subsequent vectors grow
    the shared workspace. Ownership uses an upper bound, not equality with
    the current header, so it composes across all later allocations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveVectorOwnership.
Definition VectorOwned m base count:=Z.of_nat count<wordModulus/\WorkReady m 71/\WorkBlock m 71 base(W(Z.of_nat count)).
Local Opaque U W add.
Theorem vector_owned_segment m base words:WorkReady m 71->WorkSegment m 71 base words->VectorOwned m base(List.length words).
Proof.
 intros Ready Segment;pose proof(work_segment_length _ _ _ _ Ready Segment)as Bound.
 destruct Segment as[Positive[Header Cells]];split;[exact Bound|split;[exact Ready|split;[exact Positive|]]].
 rewrite U_W,Z.mod_small by lia;lia.
Qed.
Theorem vector_owned_growth m final base count:
 VectorOwned m base count->WorkReady final 71->U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->VectorOwned final base count.
Proof.
 intros[Bound[Ready Block]]After Growth;split;[exact Bound|split;[exact After|eapply work_block_header_growth;[exact Block|exact Growth]]].
Qed.
Theorem owned_name_vector_retained names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base values:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 VectorOwned m base(List.length values)->NameVector m base values->WorkPrefix m final 71(readWord m(tier0 71)(W 0))->NameVector final base values.
Proof.
 intros Before After[Bound[Ready Block]]Vector Prefix index value Found.
 assert(Index:(index<List.length values)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 assert(Offset:U(W(Z.of_nat index))<U(W(Z.of_nat(List.length values)))).
 { rewrite !U_W,!Z.mod_small by lia;lia. }
 rewrite Prefix by exact(proj1(proj2(work_block_address m 71 base(W(Z.of_nat(List.length values)))(W(Z.of_nat index))Ready Block Offset))).
 eapply declaration_name_frame;[exact Before|exact After|apply Vector;exact Found].
Qed.
Theorem owned_expression_vector_retained names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base values:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 VectorOwned m base(List.length values)->ExprVector levels m base values->WorkPrefix m final 71(readWord m(tier0 71)(W 0))->ExprVector levels final base values.
Proof.
 intros Before After[Bound[Ready Block]]Vector Prefix index value Found.
 assert(Index:(index<List.length values)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 assert(Offset:U(W(Z.of_nat index))<U(W(Z.of_nat(List.length values)))).
 { rewrite !U_W,!Z.mod_small by lia;lia. }
 rewrite Prefix by exact(proj1(proj2(work_block_address m 71 base(W(Z.of_nat(List.length values)))(W(Z.of_nat index))Ready Block Offset))).
 eapply declaration_expression_frame;[exact Before|exact After|apply Vector;exact Found].
Qed.
End AguaLFrontInductiveVectorOwnership.
Print Assumptions AguaLFrontInductiveVectorOwnership.owned_expression_vector_retained.
