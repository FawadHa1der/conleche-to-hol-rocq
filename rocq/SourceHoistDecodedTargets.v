(** The complete ordered operation scan has identical target slots for
    physical byte-string declarations and their rich UTF-8 interpretations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax AguaLFrontUtf8Declarations SourceUsedConstants SourceHoistTargets SourceHoistTargetBounds
 SourceHoistDecodedMetadata SourceHoistDecodedIndex SourceHoistDecodedGround.
Import ListNotations AguaLFrontUtf8Declarations SourceHoistDecodedIndex.
Unset Implicit Arguments.
Module SourceHoistDecodedTargets.
Theorem record raw rich index target before after:
 Related raw rich->List.length target=List.length raw->SourceHoistTargetBounds.TargetBelow(S index)target->
 decodeDeclaration before=Some after->
 SourceHoistTargets.record rich index target after=SourceHoistTargets.record raw index target before.
Proof.
 intros Relation Length Below Decode;unfold SourceHoistTargets.record.
 rewrite(SourceHoistDecodedMetadata.operation _ _ Decode);destruct(SourceUsedConstants.operation before);[|reflexivity].
 apply SourceHoistDecodedGround.grounds;assumption.
Qed.
Theorem scan records decoded:Related records decoded->forall raw rich index target,
 Related raw rich->List.length target=List.length raw->SourceHoistTargetBounds.TargetBelow(S index)target->
 SourceHoistTargets.scan rich index decoded target=SourceHoistTargets.scan raw index records target.
Proof.
 intro Records;induction Records as[|before after rest tail Head Tail IH];intros raw rich index target Relation Length Below;cbn[SourceHoistTargets.scan];[reflexivity|].
 rewrite(record raw rich index target before after Relation Length Below Head);apply IH;[exact Relation| |].
 - apply SourceHoistTargets.record_length;exact Length.
 - apply(SourceHoistTargetBounds.weaken(S index)(S(S index)));[lia|].
   apply SourceHoistTargetBounds.record;try assumption;lia.
Qed.
Theorem targets raw rich:Related raw rich->SourceHoistTargets.targets rich=SourceHoistTargets.targets raw.
Proof.
 intro Relation;unfold SourceHoistTargets.targets;rewrite <-(Forall2_length Relation).
 apply scan;try exact Relation;[apply repeat_length|apply SourceHoistTargetBounds.none_below].
Qed.
End SourceHoistDecodedTargets.
Print Assumptions SourceHoistDecodedTargets.targets.
