(** Writes to enclosing record fields leave the separate physical rule arena
    and every complete typed rule vector unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleVectorFrame.
Local Opaque U W add.
Theorem work_ready_frame allowed m final array:
 WordStoreFrame allowed m final->~In array allowed->WorkReady m array->WorkReady final array.
Proof.
 intros Frame Other Ready;unfold WorkReady,WorkSmall,readWord in *.
 rewrite(word_store_arrays _ _ _ Frame(tier0 array)Other);exact Ready.
Qed.
Theorem work_read_frame allowed m final array index:
 WordStoreFrame allowed m final->~In array allowed->readWord final(tier0 array)index=readWord m(tier0 array)index.
Proof. intros Frame Other;unfold readWord;rewrite(word_store_arrays _ _ _ Frame(tier0 array)Other);reflexivity. Qed.
Theorem rule_vector_frame allowed m final base records:
 WordStoreFrame allowed m final->~In 71%nat allowed->RuleVector m base records->RuleVector final base records.
Proof.
 intros Frame Other Vector index record Found;destruct(Vector index record Found)as[[Ready Block]Stored].
 split.
 - split;[eapply work_ready_frame;[exact Frame|exact Other|exact Ready]|].
   unfold WorkBlock,readWord in *;rewrite(word_store_arrays _ _ _ Frame(tier0 71)Other);exact Block.
 - intros field Bound;destruct(Stored field Bound)as[Read Range];split;[|exact Range].
   unfold readWord;rewrite(word_store_arrays _ _ _ Frame(tier0 71)Other);exact Read.
Qed.
End AguaLFrontInductiveRuleVectorFrame.
Print Assumptions AguaLFrontInductiveRuleVectorFrame.rule_vector_frame.
