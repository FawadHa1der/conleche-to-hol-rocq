(** One initialized, interleaved value-level execution. Workers take
    actual residual query and individual resolver invoke/tick steps and may publish only their ready packet.
    Shared records execute the actual get/tryTake/set/tick operations.
    Scheduler calls, cancellation and native object effects require
    their separate projections into this operational layer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseFinePhase SourcePromiseProtocol
 SourceDeferredPromiseLookup SourceInstallPublicationControl SourceInstallPublicationArray ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineGlobalExecution.
Module W:=SourcePromiseFinePhase.
Module R:=SourceInstallPublicationControl.
Record State:=state{
 promises:list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot);
 workers:nat->W.Phase;
 records:list(R.State W.Packet)}.
Definition replace(ws:nat->W.Phase)owner phase:=fun other=>if other=?owner then phase else ws other.
Definition initial n:=state(repeat(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)n)
 (fun _=>W.Idle)(SourceInstallPublicationArray.initial W.Packet n).
Definition changed s owner phase out:=state out(replace(workers s)owner phase)(records s).
Definition recorded s key cell:=state(promises s)(workers s)(ExportRoundsSet.set(R.State W.Packet)(records s)key cell).
Definition published s owner key cell:=state(promises s)(replace(workers s)owner W.Idle)
 (ExportRoundsSet.set(R.State W.Packet)(records s)key cell).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Inductive Step:State->State->Prop:=
 |worker:forall s owner out phase,
 W.Step mode fuel pins ds hash parts owner(promises s)(workers s owner)out phase->
 Step s(changed s owner phase out)
 |read:forall s key cell owner out,nth_error(records s)key=Some cell->
 R.get W.Packet owner cell=Some out->Step s(recorded s key out)
 |claim:forall s key cell owner out,nth_error(records s)key=Some cell->
 R.take W.Packet owner cell=Some out->Step s(recorded s key out)
 |publish:forall s key cell owner packet out,nth_error(records s)key=Some cell->
 workers s owner=W.Ready key packet->R.publish W.Packet owner packet cell=Some out->Step s(published s owner key out)
 |tick:forall s key cell owner out event,nth_error(records s)key=Some cell->
 R.advance W.Packet owner cell=Some(out,event)->Step s(recorded s key out).
Inductive Trace:State->list State->State->Prop:=
 |done:forall s,Trace s[s]s
 |more:forall s mid visits out,Step s mid->Trace mid visits out->Trace s(s::visits)out.
End Program.
End SourcePromiseFineGlobalExecution.
