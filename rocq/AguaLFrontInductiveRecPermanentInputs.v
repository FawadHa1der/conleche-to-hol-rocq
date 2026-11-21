(** Actual parser limits unwrap the hydrated recursor count and both argument
    positions. Permanent writes retain all scratch source metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes
 AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits AguaLFrontInductiveArithmeticBounds.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes
 AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits AguaLFrontInductiveArithmeticBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecPermanentInputs.
Definition recMinorWord m base:=add(add(readWord m(tier0 70)(add base(W 8)))(readWord m(tier0 70)(add base(W 7))))
 (readWord m(tier0 70)(add base(W 6))).
Definition recMajorWord m base:=add(recMinorWord m base)(readWord m(tier0 70)(add base(W 5))).
Local Opaque U W add.
Theorem rec_permanent_frame m final base record:
 WordStoreFrame[68]%nat m final->RecStored m base record->RecStored final base record.
Proof.
 intros Frame Stored index Bound;specialize(Stored index Bound);unfold RecFieldStored in *;destruct(recFieldValue record index);try exact I.
 - destruct Stored as[Read Range];split;[rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read|exact Range].
 - rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split.
   + rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read.
   + exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
 - destruct Stored as[pointer[Read[Count Vector]]];exists pointer;split.
   + rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read.
   + split;[rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Count|].
     eapply rule_vector_frame;[exact Frame|cbn;intuition discriminate|exact Vector].
Qed.
Lemma bounded_natural_word value:Z.of_nat value<1000000000000000000->
 U(W(Z.of_nat value))=Z.of_nat value/\Bounded(W(Z.of_nat value)).
Proof. intro Bound;assert(Value:U(W(Z.of_nat value))=Z.of_nat value)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia);split;[exact Value|unfold Bounded;rewrite Value;exact Bound]. Qed.
Theorem rec_permanent_positions m base record:
 RecStored m base record->RecLimits record->
 U(recMinorWord m base)=Z.of_nat(recNumParams record+recNumMotives record+recNumMinors record)/\
 U(recMajorWord m base)=Z.of_nat(recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record).
Proof.
 intros Stored Limits;destruct(rec_limits_arithmetic record Limits)as[Params[Motives[Minors[Indices Rules]]]].
 destruct(Stored 8%nat ltac:(lia))as[ParamsRead ParamsRange].
 destruct(Stored 7%nat ltac:(lia))as[MotivesRead MotivesRange].
 destruct(Stored 6%nat ltac:(lia))as[MinorsRead MinorsRange].
 destruct(Stored 5%nat ltac:(lia))as[IndicesRead IndicesRange].
 change(readWord m(tier0 70)(add base(W 8))=W(Z.of_nat(recNumParams record)))in ParamsRead.
 change(readWord m(tier0 70)(add base(W 7))=W(Z.of_nat(recNumMotives record)))in MotivesRead.
 change(readWord m(tier0 70)(add base(W 6))=W(Z.of_nat(recNumMinors record)))in MinorsRead.
 change(readWord m(tier0 70)(add base(W 5))=W(Z.of_nat(recNumIndices record)))in IndicesRead.
 destruct(bounded_natural_word _ Params)as[P PB];destruct(bounded_natural_word _ Motives)as[M MB].
 destruct(bounded_natural_word _ Minors)as[N NB];destruct(bounded_natural_word _ Indices)as[I IB].
 unfold recMajorWord,recMinorWord;rewrite ParamsRead,MotivesRead,MinorsRead,IndicesRead.
 split;[rewrite add_three by assumption|rewrite add_four by assumption];rewrite P,M,N;try rewrite I;repeat rewrite Nat2Z.inj_add;reflexivity.
Qed.
Theorem rec_permanent_rules_input m base record:
 RecStored m base record->RecLimits record->
 RuleVector m(readWord m(tier0 70)(add base(W 9)))(recRules record)/\
 U(readWord m(tier0 70)(add base(W 10)))=Z.of_nat(List.length(recRules record)).
Proof.
 intros Stored Limits;destruct(Stored 9%nat ltac:(lia))as[pointer[Read[Count Vector]]].
 change(readWord m(tier0 70)(add base(W 9))=pointer)in Read;rewrite Read;split;[exact Vector|].
 rewrite Count,U_W;apply Z.mod_small;pose proof(Limits 9%nat ltac:(lia))as Range;change(Z.of_nat(List.length(recRules record))<wordModulus)in Range;lia.
Qed.
End AguaLFrontInductiveRecPermanentInputs.
Print Assumptions AguaLFrontInductiveRecPermanentInputs.rec_permanent_positions.
Print Assumptions AguaLFrontInductiveRecPermanentInputs.rec_permanent_rules_input.
