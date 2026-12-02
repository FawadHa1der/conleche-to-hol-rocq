(** An accepting literal commit loop constructs its consumed packet vector.
    Each entry comes from an executed acquisition after the preceding actual
    report returned. Delivery is a theorem, not an interpreter premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseReportedProgram SourceParallelRuntimeControlledLoop
 SourceDiagnosticInstallPacket SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit
 SourcePins SourceDiagnosticInstallFold SourceDiagnosticComplete CachedInstallDriver SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledLoopAccepted.
Module P:=SourcePromiseReportedProgram.
Module R:=SourceParallelRuntimeControlledLoop.
Module O:=SourceDiagnosticParallelCommit.
Module Packet:=SourceDiagnosticInstallPacket.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner stride total t0:nat)(vis:list nat).
Theorem accepted rest:forall k i c fe pend before trace after calls installed,
 R.Run mode fuel pins ds hash parts base gate jobs owner stride total t0(P.loop mode fuel pins vis rest k i c fe pend)
 before trace after calls(Normal(O.Verdict(inr installed)))->
 exists packets,length packets=length rest /\
 (forall index packet,nth_error packets index=Some packet->In(k+index,Some packet)calls) /\
 forall front,length front=k->
 SourceDiagnosticPacketCommit.loop mode fuel pins vis(front++map(@Some Packet.Packet)packets)rest k i c fe pend=
 O.Verdict(inr installed).
Proof.
 induction rest as[|d rest IH];intros k i c fe pend before trace after calls installed Run.
 - cbn[P.loop]in Run.
   destruct(R.return_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Run)
   as[State[Trace[Calls Result]]].
   injection Result as Result;subst after trace calls installed;exists[];split;[reflexivity|split].
   + intros[|index]packet At;discriminate.
   + intros;reflexivity.
 - cbn[P.loop]in Run.
   destruct(R.report_normal_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ _ _ Run)
   as[prefix[reported[suffix[Trace[Report Next]]]]].
   destruct(nth_error vis k)as[v|]eqn:Counter;[destruct(v=?c)eqn:Equal|].
   2,3:destruct(R.return_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Next)as[_[_[_ Impossible]]];discriminate.
   apply Nat.eqb_eq in Equal;subst v.
   destruct(R.acquire_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ _ Next)
   as[mid[answer[tail[Calls[Call Tail]]]]].
   destruct answer as[[[key result]good]|];cbn beta iota zeta in Tail.
   2:destruct(R.return_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Tail)as[_[_[_ Impossible]]];discriminate.
   destruct(key=?k)eqn:Index.
   2:destruct(R.return_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Tail)as[_[_[_ Impossible]]];discriminate.
   apply Nat.eqb_eq in Index;subst key;destruct good.
   2:{ destruct(SourcePins.andPinOk d).
       - destruct(R.return_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Tail)as[_[_[_ Impossible]]];discriminate.
       - destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d);
         destruct(R.return_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Tail)as[_[_[_ Impossible]]];discriminate. }
   destruct result as[error|[[constants tables]group]].
   1:destruct(R.return_inv mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Tail)as[_[_[_ Impossible]]];discriminate.
   destruct(IH _ _ _ _ _ _ _ _ _ _ Tail)as[packets[Size[Received Fold]]].
   exists(Packet.make k(inr(constants,tables,group))true::packets);split.
   + cbn[length];rewrite Size;reflexivity.
   + split.
     * intros[|index]packet At;cbn[nth_error]in At.
       -- injection At as Equal;subst packet;rewrite Nat.add_0_r,Calls;left;reflexivity.
       -- rewrite Calls;right;replace(k+S index)with(S k+index)by lia;apply Received;exact At.
     * intros front Length;cbn[map SourceDiagnosticPacketCommit.loop];rewrite Counter,Nat.eqb_refl.
       rewrite nth_error_app2 by lia;rewrite Length,Nat.sub_diag;cbn[nth_error Packet.make];rewrite Nat.eqb_refl.
       pose proof(Fold(front++[Some(Packet.make k(inr(constants,tables,group))true)])
        ltac:(rewrite length_app,Length;cbn[length];lia))as NextFold.
       rewrite<-app_assoc in NextFold;cbn[app]in NextFold;exact NextFold.
Qed.
End Program.
End SourceParallelRuntimeControlledLoopAccepted.

Print Assumptions SourceParallelRuntimeControlledLoopAccepted.accepted.
