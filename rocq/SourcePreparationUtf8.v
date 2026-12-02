(** Source preparation commutes with successful UTF-8 declaration decoding.
    The target vector equality follows from complete graph reachability. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Declarations SourceHoistSort SourceHoistTargets SourcePreparation SourcePrepareFront
 SourceHoistDecodedIndex SourceHoistDecodedTargets SourcePrepareDecodedFront.
Import ListNotations AguaLFrontUtf8Declarations SourceHoistDecodedIndex.
Unset Implicit Arguments.
Module SourcePreparationUtf8.
Theorem selected raw rich:Related raw rich->forall order,
 Related(map(fun index=>nth index raw(DeclBasis BasisFalse))order)(map(fun index=>nth index rich(DeclBasis BasisFalse))order).
Proof. intros Relation order;induction order;cbn[map];[constructor|constructor;[apply nth_decoded;exact Relation|exact IHorder]]. Qed.
Theorem hoist raw rich:Related raw rich->Related(fst(SourcePreparation.hoist raw))(fst(SourcePreparation.hoist rich)).
Proof.
 intro Relation;unfold SourcePreparation.hoist;rewrite(SourceHoistDecodedTargets.targets raw rich Relation).
 destruct(SourceHoistTargets.empty(SourceHoistTargets.targets raw));[exact Relation|].
 unfold SourceHoistSort.applyHoist;cbn[fst];rewrite <-(Forall2_length Relation);apply selected;exact Relation.
Qed.
Theorem prepare pre decodedPre raw rich:Related pre decodedPre->Related raw rich->
 Related(SourcePreparation.prepare pre raw)(SourcePreparation.prepare decodedPre rich).
Proof.
 intros Prelude Records;pose proof(SourcePrepareDecodedFront.front pre decodedPre Prelude raw rich Records)as Front.
 unfold SourcePreparation.prepare,SourcePreparation.prepareD.
 destruct(SourcePrepareFront.front pre raw)as[front rest],(SourcePrepareFront.front decodedPre rich)as[decoded tail].
 cbn[fst snd]in Front;destruct Front as[Prefix Suffix].
 assert(Before:Related(front++rest)(decoded++tail))by(apply Forall2_app;assumption).
 pose proof(hoist _ _ Before)as Result.
 destruct(SourcePreparation.hoist(front++rest))as[out moved],(SourcePreparation.hoist(decoded++tail))as[decodedOut decodedMoved].
 cbn[fst SourcePreparation.declarations]in Result|-*;exact Result.
Qed.
End SourcePreparationUtf8.
Print Assumptions SourcePreparationUtf8.prepare.
