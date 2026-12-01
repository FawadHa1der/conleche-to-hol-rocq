(** Acceptance of the full value-control interpreter selects precisely
    the ordered accepting acquisition path. All other source branches
    are excluded by their computed return values, not by an input guard. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCommitProgram SourcePromiseCommitInterpreter
 SourcePromiseAcceptedCommit SourceDiagnosticInstallPacket SourceDiagnosticParallelCommit
 SourcePins SourceDiagnosticInstallFold SourceDiagnosticComplete CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseCommitInterpreted.
Module P:=SourcePromiseCommitProgram.
Module I:=SourcePromiseCommitInterpreter.
Module A:=SourcePromiseAcceptedCommit.
Module O:=SourceDiagnosticParallelCommit.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat)(vis:list nat).
Theorem accepted rest:forall k i c fe pend before after answers installed,
 I.Run mode fuel pins ds hash parts base gate jobs(P.loop mode fuel pins vis rest k i c fe pend)
 before after answers(O.Verdict(inr installed))->
 exists packets,answers=map(@Some SourceDiagnosticInstallPacket.Packet)packets /\
 A.Run mode fuel pins ds hash parts base gate jobs vis rest k i c fe pend before after packets installed.
Proof.
 induction rest as[|d rest IH];intros k i c fe pend before after answers installed Run.
 - cbn[P.loop]in Run.
   destruct(I.return_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ Run)as[State[Answers Result]].
   injection Result as Result;subst after answers installed;exists[];split;[reflexivity|constructor].
 - cbn[P.loop]in Run.
   destruct(nth_error vis k)as[v|]eqn:Counter;
   [destruct(v=?c)eqn:Equal|].
   2,3:destruct(I.return_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ Run)as[_[_ Impossible]];discriminate.
   apply Nat.eqb_eq in Equal;subst v.
   destruct(I.acquire_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ Run)
   as[visits[mid[answer[tail[Answers[Call Next]]]]]].
   destruct answer as[[[key result]good]|];cbn beta iota zeta in Next.
   2:destruct(I.return_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ Next)as[_[_ Impossible]];discriminate.
   destruct(key=?k)eqn:Index.
   2:destruct(I.return_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ Next)as[_[_ Impossible]];discriminate.
   apply Nat.eqb_eq in Index;subst key.
   destruct good.
   2:{ destruct(SourcePins.andPinOk d).
       - destruct(I.return_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ Next)as[_[_ Impossible]];discriminate.
       - destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d);
         destruct(I.return_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ Next)as[_[_ Impossible]];discriminate. }
   destruct result as[error|[[constants tables]group]].
   1:destruct(I.return_inv mode fuel pins ds hash parts base gate jobs _ _ _ _ _ Next)as[_[_ Impossible]];discriminate.
   destruct(IH _ _ _ _ _ _ _ _ _ Next)as[packets[Packets Accepted]].
   exists(SourceDiagnosticInstallPacket.make k(inr(constants,tables,group))true::packets).
   split;[rewrite Answers,Packets;reflexivity|].
   eapply A.more;[exact Counter|exact Call|exact Accepted].
Qed.
End Program.
End SourcePromiseCommitInterpreted.
