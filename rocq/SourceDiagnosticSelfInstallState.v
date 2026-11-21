(** Record-order commit self-installation from fresh promises/references.
    A step executes peek, claim, worker, promise publication and record
    store. None denotes suspension/no finite result, not a source error;
    the fresh-state invariant proves this branch always completes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDiagnosticCommitAcquire SourceDiagnosticPromiseConstruction
 SourceDiagnosticPromiseView SourceDiagnosticInstallPacket SourceDiagnosticInstallPublication
 SourceInstallRecordCalls SourceInstallRecordState SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticSelfInstallState.
Module A:=SourceDiagnosticCommitAcquire.
Module C:=SourceDiagnosticPromiseConstruction.
Module V:=SourceDiagnosticPromiseView.
Module P:=SourceDiagnosticInstallPacket.
Module R:=SourceInstallRecordCalls.
Module S:=SourceInstallRecordState.
Module T:=SourceTypedRefProtocol.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(owner:nat).
Definition initialRefs:list A.Ref:=repeat(T.initial(S.Free P.Packet))(length ds).
Definition initial:=(C.initial ds,initialRefs).
Definition step states(refs:list A.Ref)k:=match nth_error refs k with
 |None=>None|Some ref=>match A.fetch mode fuel pins ds hash parts states ref owner k with
   |Some(A.Available next stored q)=>Some(next,ExportRoundsSet.set A.Ref refs k stored,q)
   |_=>None end end.
Definition Ready k states(refs:list A.Ref):=C.Ready mode fuel pins ds hash parts k states /\
 length refs=length ds /\ forall j,k<=j->j<length ds->exists ref,
 nth_error refs j=Some ref /\ R.Ready P.Packet(S.Free P.Packet)ref.
Theorem initial_ready:Ready 0(fst initial)(snd initial).
Proof.
 split;[apply C.initial_ready|split;[unfold initial,initialRefs;cbn[snd];apply repeat_length|]].
 intros j After Inside;exists(T.initial(S.Free P.Packet));split.
 - unfold initial,initialRefs;cbn[snd];apply C.repeat_at;exact Inside.
 - apply R.initial_ready.
Qed.
Theorem complete k states refs:0<parts->k<length ds->Ready k states refs->exists next stored,
 step states refs k=Some(next,stored,SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k) /\
 Ready(S k)next stored.
Proof.
 intros Parts Inside[[Size[Before[Settled Future]]][RefSize Free]].
 destruct(Free k(Nat.le_refl k)Inside)as[ref[At ReadyRef]].
 destruct(A.free mode fuel pins ds hash parts states ref owner k Parts Inside
  (Future k(Nat.le_refl k)Inside)Before ReadyRef)
 as[next[stored[Installed[Stored[After[NextSize[Observed Others]]]]]]].
 exists next,(ExportRoundsSet.set A.Ref refs k stored);split.
 - unfold step;rewrite At,Installed;reflexivity.
 - split.
   + split;[rewrite NextSize;exact Size|split;[exact After|split]].
     * intros j Earlier;destruct(Nat.eq_dec j k)as[->|Different].
       -- destruct Observed as[out[Found Read]];exists out,
          (SourceDiagnosticWorkerResult.SourceDiagnosticWorkerResult.slotOfRes(P.result(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k)));
          split;assumption.
       -- destruct(Settled j ltac:(lia))as[out[value[Found Read]]];exists out,value;split;[rewrite Others by exact Different;exact Found|exact Read].
     * intros j Later InRange;rewrite Others by lia;apply Future;lia.
   + split;[rewrite ExportRoundsSet.size;exact RefSize|].
     intros j Later InRange;destruct(Free j ltac:(lia)InRange)as[old[Found FreeOld]].
     exists old;split;[|exact FreeOld].
     rewrite ExportRoundsSet.lookup;assert(Different:(j=?k)=false)by(apply Nat.eqb_neq;lia);rewrite Different;exact Found.
Qed.
End Program.
End SourceDiagnosticSelfInstallState.
Print Assumptions SourceDiagnosticSelfInstallState.complete.
