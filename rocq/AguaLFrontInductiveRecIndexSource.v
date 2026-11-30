(** Pointwise source index checks compose to the exact source validateIndices
    traversal. Parser-origin bounds also make its finite-word sum exact. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportC X64Words AguaLFrontInductiveCtorCheckArithmetic.
Import ListNotations X64Words AguaLFrontInductiveCtorCheckArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecIndexSource.
Definition TypeIndexCheck owner params indices name value:=forall count,
 Syntax.Name_eqb name owner=true->ExportC.piSortTeleLen value=Some count->(params+indices=count)%nat.
Definition IndicesCheckedFrom start owner params indices names types:=forall index name value,
 (start<=index)%nat->nth_error names index=Some name->nth_error types index=Some value->
 TypeIndexCheck owner params indices name value.
Theorem indices_checked_source rn owner params indices names types:
 List.length names=List.length types->IndicesCheckedFrom 0 owner params indices names types->
 ExportC.validateIndices rn owner params indices names types=inr tt.
Proof.
 revert types;induction names as[|name names IH];intros types Length Checked;[reflexivity|].
 destruct types as[|value types];[discriminate|].
 assert(Current:TypeIndexCheck owner params indices name value)by(exact(Checked 0%nat name value ltac:(lia)eq_refl eq_refl)).
 assert(Tail:ExportC.validateIndices rn owner params indices names types=inr tt).
 { apply IH;[cbn in Length;lia|].
   intros index n ty Bound Name Value;exact(Checked(Datatypes.S index)n ty ltac:(lia)Name Value). }
 cbn[ExportC.validateIndices].
 destruct(Syntax.Name_eqb name owner)eqn:Equal;[destruct(ExportC.piSortTeleLen value)as[count|]eqn:Sort|];
 try(rewrite(Current count Equal Sort),Nat.eqb_refl);cbn[ExportC.bind];exact Tail.
Qed.
Lemma bounded_sum_exact params indices depth:Z.of_nat params<1000000000000000000->
 Z.of_nat indices<1000000000000000000->Z.of_nat depth<wordModulus->
 eqb(add(W(Z.of_nat params))(W(Z.of_nat indices)))(W(Z.of_nat depth))=true->(params+indices=depth)%nat.
Proof.
 intros Params Indices Depth Equal;apply eqb_spec in Equal;rewrite natural_words_add in Equal.
 eapply natural_words_equal;[rewrite Nat2Z.inj_add;unfold wordModulus;lia|exact Depth|exact Equal].
Qed.
End AguaLFrontInductiveRecIndexSource.
Print Assumptions AguaLFrontInductiveRecIndexSource.indices_checked_source.
