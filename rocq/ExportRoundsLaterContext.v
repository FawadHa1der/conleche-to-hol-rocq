(** Exact source ChunkCtx/RRI contracts, with checker geometry kept explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ScanTypes ExportRoundsTagged ExportRoundsCounterOrder ExportRoundsGood ExportRoundsEmbedding
 ExportRoundsSelector ExportRoundsKeys ExportRoundsBuilder ExportRoundsSegment ExportRoundsZero ExportRoundsWindow
 ExportRoundsLater ExportRoundsLate.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsGood ExportRoundsEmbedding ExportRoundsSelector.
Unset Implicit Arguments.
Module ExportRoundsLaterContext.
Definition segment A(Sel:Sel A):ExportRoundsWindow.Win->ExportRoundsSegment.Seg A:=
 match Sel in Sel B return ExportRoundsWindow.Win->ExportRoundsSegment.Seg B with
 |Names=>ExportRoundsWindow.names|Levels=>ExportRoundsWindow.levels|Expressions=>ExportRoundsWindow.expressions end.
Definition expected c low r:=ExportRoundsWindow.mkGeo c(atTable low N)(atTable low L)(atTable low E)
 (ExportRoundsBuilder.keys Name(ExportRoundsZero.names r))(ExportRoundsBuilder.keys Level(ExportRoundsZero.levels r))
 (ExportRoundsBuilder.keys Expr(ExportRoundsZero.expressions r))
 (ExportRoundsBuilder.data(ExportRoundsZero.names r))(ExportRoundsBuilder.data(ExportRoundsZero.levels r))(ExportRoundsBuilder.data(ExportRoundsZero.expressions r))
 (ExportRoundsBuilder.late(ExportRoundsZero.names r))(ExportRoundsBuilder.late(ExportRoundsZero.levels r))(ExportRoundsBuilder.late(ExportRoundsZero.expressions r))
 (ExportRoundsBuilder.slots(ExportRoundsZero.names r))(ExportRoundsBuilder.slots(ExportRoundsZero.levels r))(ExportRoundsBuilder.slots(ExportRoundsZero.expressions r)).
Record ChunkCtx defaults G P W c recs off:Prop:=mkChunkCtx{
 embedding:Emb G P(ExportRoundsWindow.c0 W)off recs;
 first_good:ExportRoundsZero.bad(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)=false;
 geometry:ExportRoundsWindow.geo W c=expected c(ctr G off)(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs);
 earlier:forall A(Sel:Sel A)e k w,e<c->ExportRoundsSegment.getAt A(segment A Sel W)e k=Some w->
   exists K',nth_error(ExportRoundsSegment.keys(segment A Sel W))e=Some K'/\Good G(ExportRoundsKeys.keyOf K' k)(inject A Sel w)}.
Definition LateAll G r s:=
 ExportRoundsLate.LateOK Name G ExportRoundsTagged.NameValue(ExportRoundsZero.names r)(ExportRoundsLater.vn s)(ExportRoundsLater.dn s)/\
 ExportRoundsLate.LateOK Level G ExportRoundsTagged.LevelValue(ExportRoundsZero.levels r)(ExportRoundsLater.vl s)(ExportRoundsLater.dl s)/\
 ExportRoundsLate.LateOK Expr G ExportRoundsTagged.ExprValue(ExportRoundsZero.expressions r)(ExportRoundsLater.ve s)(ExportRoundsLater.de s).
Definition Same(x e:ExportRoundsZero.Pend):=ExportRoundsZero.pos x=ExportRoundsZero.pos e/\
 ExportRoundsZero.kn x=ExportRoundsZero.kn e/\ExportRoundsZero.kl x=ExportRoundsZero.kl e/\
 ExportRoundsZero.ke x=ExportRoundsZero.ke e/\ExportRoundsZero.slot x=ExportRoundsZero.slot e.
Definition Sub ps ps':=forall x,In x ps'->exists e,In e ps/\Same x e.
Definition RRI G r ps s:=LateAll G r s/\Sub ps(ExportRoundsLater.pend s).
Theorem sub_append ps ps' e x:Sub ps ps'->In e ps->Same x e->Sub ps(ps'++[x]).
Proof.
 intros Old Inside Same y Member;apply in_app_or in Member as[Member|Member];[apply Old;exact Member|].
 cbn[In]in Member;destruct Member as[<-|Impossible];[exists e;auto|contradiction].
Qed.
End ExportRoundsLaterContext.
