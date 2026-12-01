(** Finite local block additions in the exact source push order.
    These lists carry no captured environment or promise answers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts CachedBlockInstall SourceIndex SourcePromiseLocalIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseBlockLists.
Module B:=InductiveBlocks.
Module L:=SourcePromiseLocalIndex.
Module K:=CachedBlockInstall.
Fixpoint formers p isRec cvs i added:=match cvs with
 |[]=>added|cv::rest=>formers p isRec rest(S i)(CIInd cv(B.blockCapsAt p i isRec)::added)end.
Fixpoint constructors np ctors added:=match ctors with
 |[]=>added|(cv,nf)::rest=>constructors np rest(CICtor cv np nf::added)end.
Fixpoint blocks np ctors added:=match ctors with
 |[]=>added|cs::rest=>blocks np rest(constructors np cs added)end.
Theorem formers_exact p isRec cvs:forall i added fe,
 L.extend fe(formers p isRec cvs i added)=K.consBlockInds p isRec cvs i(L.extend fe added).
Proof. induction cvs;intros;cbn[formers K.consBlockInds];[reflexivity|rewrite IHcvs;reflexivity]. Qed.
Theorem constructors_exact np ctors:forall added fe,
 L.extend fe(constructors np ctors added)=K.consSumCtors np ctors(L.extend fe added).
Proof. induction ctors as[|[cv nf]rest IH];intros;cbn[constructors K.consSumCtors];[reflexivity|rewrite IH;reflexivity]. Qed.
Theorem blocks_exact np ctors:forall added fe,
 L.extend fe(blocks np ctors added)=K.consBlockCtors np ctors(L.extend fe added).
Proof. induction ctors;intros;cbn[blocks K.consBlockCtors];[reflexivity|rewrite IHctors,constructors_exact;reflexivity]. Qed.
End SourcePromiseBlockLists.
Print Assumptions SourcePromiseBlockLists.formers_exact.
Print Assumptions SourcePromiseBlockLists.blocks_exact.
