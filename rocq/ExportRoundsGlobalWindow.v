(** Exact source GOK.window: actual successful owner finish outputs advance the
    reachable serial byte parser, published tables, declarations and counters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportStreamScan ExportStreamReached ExportRoundsPages ExportRoundsHolds
 ExportRoundsWindow ExportRoundsChunkOffsets ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowPublication
 ExportRoundsWindowGoodTables ExportRoundsWindowSerial ExportRoundsDeclarations ExportRoundsByteWindow
 ExportRoundsFinishing ExportRoundsFinishDeclarations ExportRoundsGlobal.
Import ListNotations ExportRoundsWindowInvariant ExportRoundsFinishing ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportRoundsGlobalWindow.
Definition after width g bs W ps:=mkGSt(published(prior g)W ps)(ExportRoundsWindow.cEnd W)(declarations g++joinD ps)
 (lineNo g+length(ExportRoundsChunkOffsets.chunkRecs width bs))(total g+ExportRoundsByteWindow.byteSize bs).
Theorem line_count width bs:length(ExportRoundsChunkOffsets.chunkRecs width bs)=
 fold_right Nat.add 0(map(fun b=>length(ExportRoundsChunkOffsets.recsOf width b))bs).
Proof. unfold ExportRoundsChunkOffsets.chunkRecs;rewrite<-ExportRoundsChunkOffsets.sum_length,map_map;reflexivity. Qed.
Theorem window defaults width g bs W ps:GOK width g->WinInv defaults width(prior g)bs W->
 ExportRoundsWindow.c0 W=counters g->AllFinished defaults width(prior g)bs W ps->0<length bs->
 total g+ExportRoundsByteWindow.byteSize bs<width->GOK width(after width g bs W ps).
Proof.
 intros[st[Reached[Held[Decls Prior]]]]Inv Start Finished Positive Size.
 rewrite<-Start in Held,Prior.
 assert(Full:forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true).
 {intros c Inside;assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Inside).
  destruct(chunk defaults width(prior g)bs W ps c(nth c bs[])Finished Found)as[x[At[_[_[_[End[Full Run]]]]]]];exact Full. }
 assert(Declarations:forall c b,nth_error bs c=Some b->exists ds,ExportRoundsDeclarations.chunkDecls(prior g)W c(ExportRoundsChunkOffsets.recsOf width b)=Some ds).
 {intros c b Found;destruct(chunk defaults width(prior g)bs W ps c b Finished Found)as[x[At[_[_[_[_[_ Run]]]]]]];exists(ds x);exact Run. }
 assert(Ends:forall b,In b bs->ExportRoundsByteWindow.scanEnds b(ExportStreamScan.scanChunk width b)=true).
 {intros b InB;apply In_nth_error in InB as[c Found].
  destruct(chunk defaults width(prior g)bs W ps c b Finished Found)as[x[At[_[_[_[End Rest]]]]]];exact End. }
 assert(Owners:0<length ps)by(rewrite(proj1 Finished);exact Positive).
 set(P':=published(prior g)W ps).
 assert(Equal:P'=ExportRoundsWindowPublication.prior_after defaults(prior g)W(length ps))by(apply publication with(width:=width)(bs:=bs);exact Finished).
 assert(View:ExportRoundsWindowGoodTables.View(prior g)W P').
 {rewrite Equal;intros A Sel j;exact(proj2(ExportRoundsWindowPublication.publication defaults width(prior g)bs W(length ps)Inv Full Prior Owners A Sel)j). }
 pose proof(ExportRoundsWindowSerial.serial defaults width(prior g)bs W(length ps)st(lineNo g)Inv Full Prior Owners Declarations Held)as[PriorNext[next[Run[HeldNext Output]]]].
 rewrite<-Equal in PriorNext,HeldNext,Output.
 exists next;cbn[after prior counters declarations lineNo total];fold P';split.
 - apply ExportRoundsByteWindow.reached with(st:=st)(number:=lineNo g);[exact Reached|exact Ends|exact Size|exact Run].
 - split;[exact HeldNext|split;[|exact PriorNext]].
   rewrite Output,(ExportRoundsFinishDeclarations.joined defaults width(prior g)bs W P' ps(st_decls st)Inv Finished View),Decls;reflexivity.
Qed.
End ExportRoundsGlobalWindow.
Print Assumptions ExportRoundsGlobalWindow.window.
