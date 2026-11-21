(** Physical append preserves a whole source-ordered vector and derives
    the loop counter's non-wrapping increment from actual capacity bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveWorkSegmentAppend AguaLFrontInductiveIdsPost.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveWorkSegmentAppend AguaLFrontInductiveIdsPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsSegment.
Local Opaque U W add.
Lemma work_segment_length m array base values:
 WorkReady m array->WorkSegment m array base values->Z.of_nat(List.length values)<wordModulus.
Proof. intros[Small Ready][Positive[Header Rows]];unfold WorkSmall in Small;lia. Qed.
Theorem ind_ids_append_segment m final base values count value:
 WorkReady m 71->WorkSegment m 71 base values->U count=Z.of_nat(List.length values)->IndIdsAppend m final value->
 WorkSegment final 71 base(values++[value])/\U(add count(W 1))=Z.of_nat(List.length(values++[value]))/\
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0)).
Proof.
 intros Ready Segment Count[After[Frame[fresh[Fresh[Header[Stored Prefix]]]]]].
 pose proof(work_segment_append m final 71 base values fresh value Ready Segment Fresh Header Stored Prefix)as Extended.
 split;[exact Extended|split;[|rewrite Header,Fresh;lia]].
 pose proof(work_segment_length final 71 base(values++[value])After Extended)as Bound.
 rewrite length_app in Bound|-*;cbn[List.length]in Bound|-*;rewrite Nat2Z.inj_add in Bound|-*.
 rewrite add_unsigned,Count;change(U(W 1))with 1;apply Z.mod_small;lia.
Qed.
Lemma work_prefix_refl m array top:WorkPrefix m m array top.
Proof. intros i Inside;reflexivity. Qed.
Lemma work_prefix_trans m middle final array top:
 WorkPrefix m middle array top->WorkPrefix middle final array(readWord middle(tier0 array)(W 0))->
 U top<=U(readWord middle(tier0 array)(W 0))->WorkPrefix m final array top.
Proof. intros First Second Monotone i Inside;rewrite Second by lia;apply First;exact Inside. Qed.
End AguaLFrontInductiveIdsSegment.
Print Assumptions AguaLFrontInductiveIdsSegment.ind_ids_append_segment.
