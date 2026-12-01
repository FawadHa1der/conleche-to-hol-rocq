(** Residual goodB slot queries remain valid when other real promise
    operations interleave. Finishing the residual reconstructs the
    exact slot-query execution used by the worker packet theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseSlotProgram SourcePromiseProtocol SourceDeferredPromiseLookup SourcePromiseArrayHistory.
Unset Implicit Arguments.
Module SourcePromiseSlotPrefix.
Section Program.
Variable A:Type.
Inductive Prefix:SourcePromiseSlotProgram.Program A->list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)->
 SourcePromiseSlotProgram.Program A->list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)->Prop:=
 |same:forall states program,Prefix program states program states
 |read:forall states key continuation answer residual out,
 SourceDeferredPromiseLookup.slot states key=Some answer->Prefix(continuation answer)states residual out->
 Prefix(SourcePromiseSlotProgram.read A key continuation)states residual out
 |progress:forall states mid program residual out,
 SourcePromiseArrayHistory.Step SourceDeferredPromiseLookup.Slot states mid->
 Prefix program mid residual out->Prefix program states residual out.
Theorem append program states residual mid final out:
 Prefix program states residual mid->Prefix residual mid final out->Prefix program states final out.
Proof.
 intro Run;induction Run;intro Tail.
 - exact Tail.
 - eapply read;[exact H|apply IHRun;exact Tail].
 - eapply progress;[exact H|apply IHRun;exact Tail].
Qed.
Theorem continued program states residual mid result out:
 Prefix program states residual mid->SourcePromiseSlotProgram.Runs A residual mid result out->
 SourcePromiseSlotProgram.Runs A program states result out.
Proof.
 intro Run;induction Run;intro Tail.
 - exact Tail.
 - eapply SourcePromiseSlotProgram.queried;[exact H|apply IHRun;exact Tail].
 - eapply SourcePromiseSlotProgram.progress;[exact H|apply IHRun;exact Tail].
Qed.
Theorem finished program states result out:Prefix program states(SourcePromiseSlotProgram.ret A result)out->
 SourcePromiseSlotProgram.Runs A program states result out.
Proof. intro Run;eapply continued;[exact Run|constructor]. Qed.
Theorem advanced program states residual mid out:Prefix program states residual mid->
 SourcePromiseArrayHistory.Step SourceDeferredPromiseLookup.Slot mid out->Prefix program states residual out.
Proof. intros Before Step;eapply append;[exact Before|eapply progress;[exact Step|constructor]]. Qed.
Theorem later program states residual mid out:
 Prefix program states residual mid->SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 Prefix program states residual out.
Proof.
 intros Before Steps;revert Before;induction Steps;intro Before.
 - exact Before.
 - apply IHSteps;eapply advanced;[exact Before|exact H].
Qed.
Theorem history program states residual out:Prefix program states residual out->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out.
Proof.
 intro Run;induction Run.
 - constructor.
 - exact IHRun.
 - eapply SourcePromiseArrayHistory.more;[exact H|exact IHRun].
Qed.
End Program.
End SourcePromiseSlotPrefix.
