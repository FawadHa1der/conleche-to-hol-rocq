(** The actual former and constructor batch installers are concrete
    ordered constant deltas, independent of the initial index. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts SourceIndex SourceIndexDelta SourceDeltaAlgebra SourcePushedFrom CachedBlockInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBlockDeltas.
Module B:=InductiveBlocks.
Fixpoint formers p isRec cvs i:=match cvs with[]=>[]|cv::rest=>
 CIInd cv(B.blockCapsAt p i isRec)::formers p isRec rest(S i)end.
Definition constructors np ctors:=map(fun pair=>CICtor(fst pair)np(snd pair))ctors.
Definition groups np ctors:=concat(map(constructors np)ctors).
Theorem former_delta p isRec cvs:forall i fe,
 CachedBlockInstall.consBlockInds p isRec cvs i fe=SourceIndexDelta.pushAll(formers p isRec cvs i)fe.
Proof. induction cvs;intros;[reflexivity|cbn[CachedBlockInstall.consBlockInds formers SourceIndexDelta.pushAll];apply IHcvs]. Qed.
Theorem constructor_delta np ctors:forall fe,
 CachedBlockInstall.consSumCtors np ctors fe=SourceIndexDelta.pushAll(constructors np ctors)fe.
Proof.
 induction ctors as[|[cv nf]rest IH];intros;[reflexivity|].
 cbn[CachedBlockInstall.consSumCtors constructors map fst snd SourceIndexDelta.pushAll];apply IH.
Qed.
Theorem group_delta np ctors:forall fe,
 CachedBlockInstall.consBlockCtors np ctors fe=SourceIndexDelta.pushAll(groups np ctors)fe.
Proof.
 induction ctors as[|cs rest IH];intro fe;[reflexivity|].
 cbn[CachedBlockInstall.consBlockCtors];rewrite IH,constructor_delta.
 unfold groups;cbn[map concat];rewrite SourceDeltaAlgebra.all_append;reflexivity.
Qed.
Theorem former_pushed p isRec cvs i a b:
 SourcePushedFrom.Pushed a b(CachedBlockInstall.consBlockInds p isRec cvs i a)(CachedBlockInstall.consBlockInds p isRec cvs i b).
Proof. rewrite !former_delta;apply SourcePushedFrom.all. Qed.
Theorem constructor_pushed np ctors a b:
 SourcePushedFrom.Pushed a b(CachedBlockInstall.consBlockCtors np ctors a)(CachedBlockInstall.consBlockCtors np ctors b).
Proof. rewrite !group_delta;apply SourcePushedFrom.all. Qed.
End SourceBlockDeltas.
Print Assumptions SourceBlockDeltas.former_pushed.
Print Assumptions SourceBlockDeltas.constructor_pushed.
