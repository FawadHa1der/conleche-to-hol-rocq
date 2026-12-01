(** A single global trace supplies the common final promise view and
    the initialized record history at every visited caller endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineGlobalExecution SourcePromiseFineGlobalInvariant
 SourcePromiseFineHistory SourcePromiseFineHistoryLater SourcePromiseWorkerPacket
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceInstallPublicationArray SourcePromiseFinePhase.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineGlobalTrace.
Module G:=SourcePromiseFineGlobalExecution.
Module I:=SourcePromiseFineGlobalInvariant.
Module H:=SourcePromiseArrayHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem progress s visits out:G.Trace mode fuel pins ds hash parts s visits out->
 H.Runs SourceDeferredPromiseLookup.Slot(G.promises s)(G.promises out).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH].
 - constructor.
 - eapply SourcePromiseWorkerPacket.append;[eapply I.step_progress;exact First|exact IH].
Qed.
Theorem valid n s visits out:G.Trace mode fuel pins ds hash parts s visits out->
 I.Valid mode fuel pins ds hash parts n s->I.Valid mode fuel pins ds hash parts n out.
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH];intro Before.
 - exact Before.
 - apply IH;eapply I.step;[exact First|exact Before].
Qed.
Theorem visited n s visits out:G.Trace mode fuel pins ds hash parts s visits out->
 I.Valid mode fuel pins ds hash parts n s->forall endpoint,In endpoint visits->
 I.Valid mode fuel pins ds hash parts n endpoint /\
 H.Runs SourceDeferredPromiseLookup.Slot(G.promises endpoint)(G.promises out).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH];intros Before endpoint Member.
 - destruct Member as[Same|Impossible];[subst endpoint;split;[exact Before|constructor]|contradiction].
 - destruct Member as[Same|Member].
   + subst endpoint;split;[exact Before|].
     eapply SourcePromiseWorkerPacket.append;[eapply I.step_progress;exact First|eapply progress;exact Rest].
   + apply IH;[eapply I.step;[exact First|exact Before]|exact Member].
Qed.
Theorem record_at n visits out endpoint:G.Trace mode fuel pins ds hash parts(G.initial n)visits out->
 In endpoint visits->exists events,
 SourcePromiseFineHistory.Runs mode fuel pins ds hash parts(G.promises out)
 (SourceInstallPublicationArray.initial SourcePromiseFinePhase.Packet n)events(G.records endpoint) /\
 H.Runs SourceDeferredPromiseLookup.Slot(G.promises endpoint)(G.promises out).
Proof.
 intros Run Member.
 destruct(visited n(G.initial n)visits out Run(I.initial mode fuel pins ds hash parts n)endpoint Member)as[Valid Later].
 destruct Valid as[Good[Workers[events History]]];exists events;split;[|exact Later].
 eapply SourcePromiseFineHistoryLater.history;[exact History|exact Later].
Qed.
End Program.
End SourcePromiseFineGlobalTrace.
