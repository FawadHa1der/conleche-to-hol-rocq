(** Publication preserves all future outcomes on exactly the completed window
    buffers, including errors in a later continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Frontend ExportFastDriver ExportStreamEquiv ExportSerialChunks ExportRoundsGlobal ExportRoundsGlobalWindow
 ExportRoundsGlobalExecution ExportRoundsWindow ExportRoundsFinishing ExportOwnerGather ExportOwnerBegin ExportOwnerCollected
 ExportOwnerCommit ExportOwnerAcceptedWindow ExportOwnerFallback.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerCommitExecution.
Theorem continuation defaults width g bs vs W nr replies next:GOK width g->
 ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->
 ExportOwnerCommit.run defaults width g bs vs W replies=Some next->forall rest,
 ExportStreamEquiv.observe(ExportFastDriver.chunks width(ExportOwnerFallback.state g)[](lineNo g)(total g)(bs++rest))=
 ExportStreamEquiv.observe(ExportFastDriver.chunks width(ExportOwnerFallback.state next)[](lineNo next)(total next)rest).
Proof.
 intros Global Begin Run rest;unfold ExportOwnerCommit.run in Run.
 destruct(ExportOwnerGather.go ExportRoundsFinishing.FinPart(ExportRoundsFinishing.FinOK defaults width(prior g)W(length bs))bs replies(fun _=>None)[])as[ps|]eqn:Finish;[|discriminate].
 destruct(ExportOwnerCommit.guard width g bs W)eqn:Guard;[|discriminate];injection Run as Equal;subst next.
 unfold ExportOwnerCommit.guard in Guard;apply andb_true_iff in Guard as[Left Size];apply andb_true_iff in Left as[Positive Start].
 apply Nat.ltb_lt in Positive,Size.
 destruct(ExportOwnerBegin.successful defaults width(prior g)(counters g)bs vs W nr Begin)as[rs[Gather[Initial Rounds]]].
 destruct(ExportOwnerBegin.invariant defaults width(prior g)(counters g)bs vs W nr Begin)as[Inv C0].
 assert(Next:ExportOwnerAcceptedWindow.next width g bs W vs ps=ExportRoundsGlobalWindow.after width g bs W ps).
 {unfold ExportOwnerAcceptedWindow.next,ExportRoundsGlobalWindow.after;rewrite(ExportOwnerAcceptedWindow.lines defaults width(prior g)(counters g)bs rs vs Gather);reflexivity. }
 rewrite Next.
 destruct(ExportRoundsGlobalExecution.window defaults width g bs W ps Global Inv C0
   (ExportOwnerCollected.finished defaults width(prior g)bs W replies ps Finish)Positive Size)as[mid[Executed Eq]].
 rewrite ExportSerialChunks.continuation,Executed;apply ExportStreamEquiv.parse;exact Eq.
Qed.
End ExportOwnerCommitExecution.
Print Assumptions ExportOwnerCommitExecution.continuation.
