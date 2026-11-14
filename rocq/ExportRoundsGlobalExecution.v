(** Actual completed-window byte execution from the reconstructed prior state.
    The result is observationally equivalent to the published reconstruction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Frontend ExportStreamScan ExportStateEquiv ExportSerialChunks ExportRoundsHolds ExportRoundsPages
 ExportRoundsWindow ExportRoundsChunkOffsets ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowPublication
 ExportRoundsWindowGoodTables ExportRoundsWindowSerial ExportRoundsDeclarations ExportRoundsByteWindow ExportRoundsByteExecution
 ExportRoundsFinishing ExportRoundsFinishDeclarations ExportRoundsGlobal ExportRoundsGlobalWindow ExportRoundsFallbackState ExportOwnerFallback.
Import ListNotations ExportRoundsWindowInvariant ExportRoundsFinishing ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportRoundsGlobalExecution.
Theorem window defaults width g bs W ps:GOK width g->WinInv defaults width(prior g)bs W->
 ExportRoundsWindow.c0 W=counters g->AllFinished defaults width(prior g)bs W ps->0<length bs->
 total g+ExportRoundsByteWindow.byteSize bs<width->exists next,
 ExportSerialChunks.run width(ExportOwnerFallback.state g)[](lineNo g)(total g)bs=
 inr(next,[],lineNo(ExportRoundsGlobalWindow.after width g bs W ps),total(ExportRoundsGlobalWindow.after width g bs W ps))/\
 ExportStateEquiv.Equiv next(ExportOwnerFallback.state(ExportRoundsGlobalWindow.after width g bs W ps)).
Proof.
 intros Global Inv Start Finished Positive Size.
 pose proof(ExportRoundsGlobalWindow.window defaults width g bs W ps Global Inv Start Finished Positive Size)as GlobalNext.
 destruct Global as[old[Reached[HeldOld[DeclsOld Prior]]]].
 pose proof(ExportRoundsFallbackState.held (prior g)(counters g)(declarations g)Prior)as Held.
 change(ExportRoundsHolds.Holds(ExportOwnerFallback.state g)(ExportRoundsPages.tabs(prior g))(counters g))in Held.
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
 pose proof(ExportRoundsWindowSerial.serial defaults width(prior g)bs W(length ps)(ExportOwnerFallback.state g)(lineNo g)Inv Full Prior Owners Declarations Held)as[PriorNext[next[Run[HeldNext Output]]]].
 rewrite<-Equal in PriorNext,HeldNext,Output.
 exists next;split.
 - cbn[ExportRoundsGlobalWindow.after lineNo total];apply ExportRoundsByteExecution.run;assumption.
 - apply ExportRoundsFallbackState.equiv with(T:=ExportRoundsPages.tabs P')(c:=ExportRoundsWindow.cEnd W).
   + exact HeldNext.
   + apply ExportRoundsFallbackState.held;exact PriorNext.
   + rewrite Output,(ExportRoundsFinishDeclarations.joined defaults width(prior g)bs W P' ps(st_decls(ExportOwnerFallback.state g))Inv Finished View);reflexivity.
Qed.
End ExportRoundsGlobalExecution.
Print Assumptions ExportRoundsGlobalExecution.window.
