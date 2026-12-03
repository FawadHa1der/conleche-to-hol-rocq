(** Source-only, uncompiled. The installer's literal commitWait.get can
    temporarily empty the physical cell. Its logical value survives the
    actual signal instructions after the commit's completed arming write.
    This does not assert that every primitive step refines the older
    ControlledWait.interleave, whose physical-cell equality is stronger.
    Enclosing worker-PC selection, actor separation, native identities and
    eventual completion remain separate obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
From ConLeche Require Import SourceTypedRefSingleWriter.
From ConLeche Require Import SourceTypedRefReadOnlyValue.
From ConLeche Require Import SourceTypedRefThreadFrames.
From ConLeche Require Import SourceTypedRefSwapCall.
From ConLeche Require Import SourcePromiseSignalInstruction.
Unset Implicit Arguments.
Module SourceParallelSignalWaitValue.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module W:=SourceTypedRefSingleWriter.
Module R:=SourceTypedRefReadOnlyValue.
Module S:=SourcePromiseSignalInstruction.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
(** No constant physical-cell premise: the reference's Good invariant
    covers both an occupied cell and a value held by one reader. *)
Theorem one value before after:
 S.Step mode fuel pins ds hash parts base gate jobs owner key before after->
 P.Good value(S.wait(S.machine before))->W.Safe nat unit None(S.wait(S.machine before))->
 P.Good value(S.wait(S.machine after)) /\ W.Safe nat unit None(S.wait(S.machine after)).
Proof.
 intro Actual;destruct Actual as[s raw Call|s phase actor raw event Tick|
 s observed Reply|s observed Different|s|s raw Begin|s raw Lock|s raw Unlock|
 s sleeper raw Wake|s Empty];intros Good Safe;try exact(conj Good Safe).
 - change(P.Good value raw /\ W.Safe nat unit None raw);split.
   + eapply H.invoke_valid;[exact Good|exact Call].
   + eapply(W.invoked nat unit None owner H.Get(S.wait s)raw);[exact Safe|exact I|exact Call].
 - change(P.Good value raw /\ W.Safe nat unit None raw).
   destruct(R.tick nat unit value(S.wait s)actor raw event Good Safe Tick)as[Last[SafeOut Event]].
   split;assumption.
Qed.
Theorem history value before after:
 S.Runs mode fuel pins ds hash parts base gate jobs owner key before after->
 P.Good value(S.wait(S.machine before))->W.Safe nat unit None(S.wait(S.machine before))->
 P.Good value(S.wait(S.machine after)) /\ W.Safe nat unit None(S.wait(S.machine after)).
Proof.
 intro Actual;induction Actual as[s|s mid out First Rest IH];intros Good Safe.
 - split;assumption.
 - destruct(one value s mid First Good Safe)as[Middle SafeMid];apply IH;assumption.
Qed.
(** Arming comes from the actual set/swap protocol on the initially-zero
    commitWait reference. Good and absence of writer phases are conclusions,
    rather than additional desired-output premises. *)
Theorem armed_signals commitActor ticks armed old before after:
 SourceTypedRefSwapCall.Call nat unit commitActor(S key)(P.initial 0)ticks armed old->
 S.wait(S.machine before)=armed->
 S.Runs mode fuel pins ds hash parts base gate jobs owner key before after->
 P.Good(S key)(S.wait(S.machine after)) /\ W.Safe nat unit None(S.wait(S.machine after)).
Proof.
 intros Set Bound Actual.
 destruct(R.swap_initial nat unit 0(S key)commitActor ticks armed old Set)as[Good Available].
 assert(Safe:W.Safe nat unit None armed)by(apply R.available_safe;exact Available).
 eapply history;[exact Actual|rewrite Bound;exact Good|rewrite Bound;exact Safe].
Qed.
(** Concrete obstruction to a blanket primitive-to-old-wait erasure.
    This is the actual signal tick by its selected owner, not an arbitrary
    ambient update. Every other observer's phase stays unchanged, but the
    physical cell does not. The theorem does not claim a complete reachable
    combined driver execution or a native runtime counterexample. *)
Theorem installer_read_take s value:
 P.threads(S.wait s)owner=P.WaitingGet->P.cell(S.wait s)=Some value->
 exists out,
 S.Step mode fuel pins ds hash parts base gate jobs owner key
  (S.state s S.Waiting)(S.state out S.Waiting) /\
 P.cell(S.wait out)=None /\ P.cell(S.wait out)<>P.cell(S.wait s) /\
 (forall observer,observer<>owner->P.threads(S.wait out)observer=P.threads(S.wait s)observer).
Proof.
 intros Waiting Cell.
 set(raw:=P.mkState None(P.replace(P.threads(S.wait s))owner(P.HeldGet value false))).
 assert(Tick:P.tick owner(S.wait s)=Some(raw,P.Silent)).
 { unfold P.tick;rewrite Waiting,Cell;reflexivity. }
 exists(S.reading s raw);split.
 - eapply S.tick;exact Tick.
 - change(P.cell raw=None /\ P.cell raw<>P.cell(S.wait s) /\
    (forall observer,observer<>owner->P.threads raw observer=P.threads(S.wait s)observer)).
   split;[reflexivity|split].
   + rewrite Cell;discriminate.
   + exact(SourceTypedRefThreadFrames.tick_other nat unit(S.wait s)owner raw P.Silent Tick).
Qed.
End Program.
End SourceParallelSignalWaitValue.
