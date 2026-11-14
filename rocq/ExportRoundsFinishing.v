(** The source FinPart/FinOK contract and its actual folded page publication. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportStreamScan ExportRoundsPages ExportRoundsSelector ExportRoundsZero ExportRoundsWindow
 ExportRoundsLaterContext ExportRoundsChunkOffsets ExportRoundsAssembly ExportRoundsPageSlices ExportRoundsPagePartition
 ExportRoundsPublishedPages ExportRoundsWindowPublication ExportRoundsByteWindow ExportRoundsDeclarations ExportRoundsJoinParts.
Import ListNotations ExportRoundsSelector.
Unset Implicit Arguments.
Module ExportRoundsFinishing.
Record FinPart:=mkFinPart{pn:list(list Name);pl:list(list Level);pe:list(list Expr);ds:list Declaration}.
Definition part A(Sel:Sel A):FinPart->list(list A):=match Sel in Sel B return FinPart->list(list B)with
 |Names=>pn|Levels=>pl|Expressions=>pe end.
Definition FinOK defaults width P W owners c b x:=
 pn x=ExportRoundsPageSlices.finSlice Name(ExportRoundsZero.defaultName defaults)(ExportRoundsPages.names P)(ExportRoundsWindow.names W)owners c/\
 pl x=ExportRoundsPageSlices.finSlice Level(ExportRoundsZero.defaultLevel defaults)(ExportRoundsPages.levels P)(ExportRoundsWindow.levels W)owners c/\
 pe x=ExportRoundsPageSlices.finSlice Expr(ExportRoundsZero.defaultExpr defaults)(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions W)owners c/\
 ExportRoundsByteWindow.scanEnds b(ExportStreamScan.scanChunk width b)=true/\ExportRoundsAssembly.fullAt W c=true/\
 ExportRoundsDeclarations.chunkDecls P W c(ExportRoundsChunkOffsets.recsOf width b)=Some(ds x).
Definition AllFinished defaults width P bs W ps:=length ps=length bs/\
 forall c b x,nth_error bs c=Some b->nth_error ps c=Some x->FinOK defaults width P W(length ps)c b x.
Definition joinN ps:=ExportRoundsJoinParts.join FinPart(list Name)pn ps.
Definition joinL ps:=ExportRoundsJoinParts.join FinPart(list Level)pl ps.
Definition joinE ps:=ExportRoundsJoinParts.join FinPart(list Expr)pe ps.
Definition joinD ps:=ExportRoundsJoinParts.join FinPart Declaration ds ps.
Definition setFrom P W nn nl ne:=ExportRoundsPages.mkPrior
 (ExportRoundsPublishedPages.after Name(ExportRoundsPages.names P)(ExportRoundsWindow.names W)nn)
 (ExportRoundsPublishedPages.after Level(ExportRoundsPages.levels P)(ExportRoundsWindow.levels W)nl)
 (ExportRoundsPublishedPages.after Expr(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions W)ne).
Definition published P W ps:=setFrom P W(joinN ps)(joinL ps)(joinE ps).
Theorem part_spec defaults width P W owners c b x A(Sel:Sel A):FinOK defaults width P W owners c b x->
 part A Sel x=ExportRoundsPageSlices.finSlice A(ExportRoundsWindowPublication.default_for A Sel defaults)(pages A Sel P)(ExportRoundsLaterContext.segment A Sel W)owners c.
Proof. intros[N[L[E Rest]]];destruct Sel;assumption. Qed.
Theorem chunk defaults width P bs W ps c b:AllFinished defaults width P bs W ps->nth_error bs c=Some b->
 exists x,nth_error ps c=Some x/\FinOK defaults width P W(length ps)c b x.
Proof.
 intros[Size Finished]Found;assert(Inside:c<length ps)by(rewrite Size;apply nth_error_Some;rewrite Found;discriminate).
 destruct(nth_error ps c)as[x|]eqn:At;[exists x;split;[reflexivity|apply Finished with(c:=c);assumption]|apply nth_error_None in At;lia].
Qed.
Theorem joins defaults width P bs W ps A(Sel:Sel A):AllFinished defaults width P bs W ps->
 ExportRoundsJoinParts.join _ _ (part A Sel)ps=
 ExportRoundsPagePartition.join _ (ExportRoundsPageSlices.finSlice A(ExportRoundsWindowPublication.default_for A Sel defaults)(pages A Sel P)(ExportRoundsLaterContext.segment A Sel W)(length ps))(length ps).
Proof.
 intros[Size Finished];apply ExportRoundsJoinParts.indexed;intros c x At.
 assert(Inside:c<length bs)by(rewrite<-Size;apply nth_error_Some;rewrite At;discriminate).
 assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Inside).
 apply part_spec with(width:=width)(b:=nth c bs[]);apply Finished;assumption.
Qed.
Theorem publication defaults width P bs W ps:AllFinished defaults width P bs W ps->
 published P W ps=ExportRoundsWindowPublication.prior_after defaults P W(length ps).
Proof.
 intro Finished;pose proof(joins defaults width P bs W ps Name Names Finished)as N;
 pose proof(joins defaults width P bs W ps Level Levels Finished)as L;
 pose proof(joins defaults width P bs W ps Expr Expressions Finished)as E.
 cbn[part]in N,L,E;unfold published,setFrom,joinN,joinL,joinE;rewrite N,L,E;reflexivity.
Qed.
End ExportRoundsFinishing.
Print Assumptions ExportRoundsFinishing.publication.
