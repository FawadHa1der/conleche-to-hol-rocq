(** The initialized global execution derives both every worker prefix
    and the entire shared record history. Publication provenance is
    extracted from the publishing worker's reached ready phase. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseGlobalExecution SourcePromiseWorkerPhase
 SourcePromiseWorkerPhaseInvariant SourcePromiseWorkerHistory SourcePromiseWorkerHistoryLater
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceInstallPublicationArray
 SourceInstallPublicationControl SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseGlobalInvariant.
Module G:=SourcePromiseGlobalExecution.
Module W:=SourcePromiseWorkerPhase.
Module I:=SourcePromiseWorkerPhaseInvariant.
Module H:=SourcePromiseArrayHistory.
Module R:=SourceInstallPublicationControl.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition Valid n s:=H.Good SourceDeferredPromiseLookup.Slot(G.promises s) /\
 (forall owner,I.Valid mode fuel pins ds hash parts(G.promises s)owner(G.workers s owner)) /\
 exists events,SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts(G.promises s)
 (SourceInstallPublicationArray.initial W.Packet n)events(G.records s).
Theorem initial n:Valid n(G.initial n).
Proof. split;[apply H.initial|split;[intro;exact I|exists[];constructor]]. Qed.
Theorem worker n s owner out phase:Valid n s->
 W.Step mode fuel pins ds hash parts owner(G.promises s)(G.workers s owner)out phase->
 Valid n(G.changed s owner phase out).
Proof.
 intros[Good[Workers[events History]]]Step.
 pose proof(W.history mode fuel pins ds hash parts owner(G.promises s)(G.workers s owner)out phase Step)as Progress.
 split;[exact(proj1(H.history SourceDeferredPromiseLookup.Slot _ _ Progress Good))|split].
 - intro other;cbn[G.changed G.promises G.workers];unfold G.replace.
   destruct(other=?owner)eqn:Same.
   + apply Nat.eqb_eq in Same;subst other;eapply I.step;[exact Step|exact Good|apply Workers].
   + eapply I.later;[apply Workers|exact Progress].
 - exists events;eapply SourcePromiseWorkerHistoryLater.history;[exact History|exact Progress].
Qed.
Theorem record n s key cell event next:Valid n s->nth_error(G.records s)key=Some cell->
 SourcePromiseWorkerHistory.Call mode fuel pins ds hash parts(G.promises s)key cell event next->
 Valid n(G.recorded s key next).
Proof.
 intros[Good[Workers[events History]]]At Call;split;[exact Good|split;[exact Workers|]].
 exists(events++[(key,event)]);eapply SourcePromiseWorkerHistoryLater.append;[exact History|].
 eapply SourcePromiseWorkerHistory.more.
 - eapply SourcePromiseWorkerHistory.indexed;[exact At|exact Call].
 - constructor.
Qed.
Theorem idle n s owner:Valid n s->
 Valid n(G.state(G.promises s)(G.replace(G.workers s)owner W.Idle)(G.records s)).
Proof.
 intros[Good[Workers History]];split;[exact Good|split;[|exact History]].
 intro other;cbn[G.promises G.workers];unfold G.replace;destruct(other=?owner);[exact I|apply Workers].
Qed.
Theorem step n s out:G.Step mode fuel pins ds hash parts s out->Valid n s->Valid n out.
Proof.
 intro Step;destruct Step as[s owner out phase Actual|s key cell owner out At Read|
 s key cell owner out At Claim|s key cell owner packet out At Ready Published|s key cell owner out event At Tick];intro Before.
 - eapply worker;eassumption.
 - eapply record;[exact Before|exact At|eapply SourcePromiseWorkerHistory.read;exact Read].
 - eapply record;[exact Before|exact At|eapply SourcePromiseWorkerHistory.claim;exact Claim].
 - change(Valid n(G.state(G.promises(G.recorded s key out))
    (G.replace(G.workers(G.recorded s key out))owner W.Idle)(G.records(G.recorded s key out)))).
   apply idle;eapply record;[exact Before|exact At|].
   eapply SourcePromiseWorkerHistory.publish;[|exact Published].
   pose proof(proj1(proj2 Before)owner)as Executed;rewrite Ready in Executed;exact Executed.
 - eapply record;[exact Before|exact At|eapply SourcePromiseWorkerHistory.tick;exact Tick].
Qed.
Theorem step_progress s out:G.Step mode fuel pins ds hash parts s out->
 H.Runs SourceDeferredPromiseLookup.Slot(G.promises s)(G.promises out).
Proof.
 intro Step;destruct Step as[s owner out phase Actual|s key cell owner out At Read|s key cell owner out At Claim|s key cell owner packet out At Ready Published|s key cell owner out event At Tick];try constructor.
 cbn[G.changed G.promises];eapply W.history;exact Actual.
Qed.
End Program.
End SourcePromiseGlobalInvariant.
