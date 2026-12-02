(** The dynamic runtime retains the established checker provenance.
    Projecting away live/control/private references retains each actual
    caller instruction and every visited record endpoint. The projection is
    derived from execution; it is not an independently supplied history.
    Live-program and private-reference histories are checked separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelCallerTrace SourceParallelCallerReceipt SourceParallelCallerHistory SourcePromiseFineHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeProjection.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition retained anchor s:=SourceParallelCallerMachine.scheduled T anchor(SourceParallelCallerMachine.caller T s).
Theorem one anchor before after:SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 retained anchor after=retained anchor before \/ SourceParallelCallerMachine.Step T mode fuel pins ds hash parts base gate jobs(retained anchor before)(retained anchor after).
Proof.
 intro Run;destruct(SourceParallelRuntimeMachine.caller_one T mode fuel pins ds hash parts base gate jobs _ _ Run)as[Same|Actual].
 - left;unfold retained;rewrite Same;reflexivity.
 - right;exact(SourceParallelCallerMachine.scheduler T mode fuel pins ds hash parts base gate jobs(retained anchor before)(SourceParallelCallerMachine.caller T after)Actual).
Qed.
Theorem history anchor before visits after:SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->exists projected,
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(retained anchor before)projected(retained anchor after) /\
 (forall endpoint,In endpoint visits->In(retained anchor endpoint)projected).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH].
 - exists[retained anchor s];split;[constructor|intros endpoint[Equal|Impossible];[subst endpoint;left;reflexivity|contradiction]].
 - destruct IH as[projected[Trace Members]];destruct(one anchor _ _ First)as[Same|Actual].
   + exists projected;split;[rewrite<-Same;exact Trace|].
     intros endpoint[Equal|Member];[subst endpoint;rewrite<-Same;eapply SourceParallelCallerTrace.first;exact Trace|apply Members;exact Member].
   + exists(retained anchor s::projected);split;[eapply SourceParallelCallerMachine.more;[exact Actual|exact Trace]|].
     intros endpoint[Equal|Member];[subst endpoint;left;reflexivity|right;apply Members;exact Member].
Qed.
Theorem receipts anchor visits projected key packet:
 (forall endpoint,In endpoint visits->In(retained anchor endpoint)projected)->
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet->SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs projected key packet.
Proof.
 intros Members Receipt;destruct Receipt as[before endpoint owner Before After Read|claimed endpoint owner cell Claimed After Body At Stored].
 - eapply SourceParallelCallerReceipt.read with(before:=retained anchor before)(endpoint:=retained anchor endpoint)(owner:=owner).
   + apply Members;exact Before.
   + apply Members;exact After.
   + exact Read.
 - eapply SourceParallelCallerReceipt.installed with(claimed:=retained anchor claimed)(endpoint:=retained anchor endpoint)(owner:=owner)(cell:=cell).
   + apply Members;exact Claimed.
   + apply Members;exact After.
   + exact Body.
   + exact At.
   + exact Stored.
Qed.
Theorem delivered anchor visits projected packets:
 (forall endpoint,In endpoint visits->In(retained anchor endpoint)projected)->
 SourceParallelCallerReceipt.Delivered T mode fuel pins ds hash parts base gate jobs visits packets->
 SourceParallelCallerReceipt.Delivered T mode fuel pins ds hash parts base gate jobs projected packets.
Proof.
 intros Members Delivery key Inside;destruct(Delivery key Inside)as[packet[At Receipt]];exists packet;split;[exact At|exact(receipts anchor visits projected key packet Members Receipt)].
Qed.
Theorem received stride programs visits after key packet:
 0<parts->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key.
Proof.
 intros Parts Run Receipt;set(anchor:=SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs).
 destruct(history anchor _ _ _ Run)as[projected[Actual Members]].
 change(SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.scheduled T anchor(SourceParallelCallerMachine.caller T anchor))projected(retained anchor after))in Actual.
 rewrite SourceParallelCallerMachine.same in Actual.
 exact(SourceParallelCallerReceipt.exact T mode fuel pins ds hash parts base gate jobs stride programs projected(retained anchor after)key packet Parts Actual(receipts anchor visits projected key packet Members Receipt)).
Qed.
End Program.
End SourceParallelRuntimeProjection.
