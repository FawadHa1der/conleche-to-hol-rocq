(** The actual ordered commit-loop control flow on finite observations.
    Each observed record index is executed by workerRes and goodB; no
    supplied result or success proof is accepted as an input. IO claim,
    wait and publication provenance is a separate refinement boundary. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexDelta SourceRecordInstall
 SourceWorkerResult SourcePins CachedPending CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCommit.
Import BlockInstallation SourceRecordInstall SourceWorkerResult.
Inductive Mismatch:=PredictedCounter|MissingResult|ResultIndex|PredictedSlot|AndPin.
Inductive Outcome:=Verdict:CachedPending.Result CachedInstallDriver.Accumulator->Outcome
 |Mispredicted:nat->nat->Mismatch->Outcome.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(missing:BlockError).
Variables(ds:list Declaration)(hash:Name->nat)(B:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (slots:SourceDeferredBase.SourceDeferredBase.Slots)(vis:list nat).
Variable replies:list(option nat).
Fixpoint loop rest k i c fe pend:Outcome:=match rest with
 |[]=>Verdict(inr(CachedInstallDriver.mkAccumulator i fe pend))
 |d::rest=>match nth_error vis k with
   |Some v=>if v=?c then match nth_error replies k with
     |Some(Some k')=>if k'=?k then
       let r:=workerRes mode fuel pins missing ds hash B slots vis k' in
       if goodB ds hash B slots vis k' r then match r with
         |inl e=>Verdict(inl(CachedPending.CheckFailure e i))
         |inr(L,Q,vg)=>loop rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta L Q fe)(pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then Mispredicted k i PredictedSlot
       else match CachedInstallDriver.declStep(immediate mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d with
         |inl e=>Verdict(inl e)|inr _=>Mispredicted k i AndPin end
       else Mispredicted k i ResultIndex
     |_=>Mispredicted k i MissingResult end
     else Mispredicted k i PredictedCounter
   |None=>Mispredicted k i PredictedCounter end end.
Definition run:=loop ds 0 0 0(SourceIndex.make Env_empty)[].
End Program.
Lemma suffix_head A(ds:list A)k:nth_error(skipn k ds)0=nth_error ds k.
Proof. revert ds;induction k;intros[|d ds];cbn;try reflexivity;apply IHk. Qed.
Lemma suffix_next A(ds:list A)k:skipn(S k)ds=tl(skipn k ds).
Proof. revert ds;induction k;intros[|d ds];cbn;try reflexivity;apply IHk. Qed.
End SourceParallelCommit.
