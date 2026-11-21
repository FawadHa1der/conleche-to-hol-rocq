(** A successful source commit has visited every record. Therefore every
    promise is resolved before stopWorkers skips its resolveAll walk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedInstallDriver SourcePins SourceDiagnosticSelfCommitState
 SourceDiagnosticSelfInstallState SourceDiagnosticParallelCommit SourceDiagnosticPromiseConstruction
 SourceDiagnosticPromiseView SourceDiagnosticInstallPublication SourceDiagnosticInstallFold SourceDiagnosticComplete.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticSelfCommitSettled.
Module C:=SourceDiagnosticSelfCommitState.
Module S:=SourceDiagnosticSelfInstallState.
Module P:=SourceDiagnosticPromiseConstruction.
Module V:=SourceDiagnosticPromiseView.
Module O:=SourceDiagnosticParallelCommit.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts owner:nat).
Lemma advanced k states refs next stored packet:0<parts->k<length ds->
 S.Ready mode fuel pins ds hash parts k states refs->
 S.step mode fuel pins ds hash parts owner states refs k=Some(next,stored,packet)->
 S.Ready mode fuel pins ds hash parts(S k)next stored.
Proof.
 intros Parts Inside Ready Run;destruct(S.complete mode fuel pins ds hash parts owner k states refs Parts Inside Ready)
 as[out[target[Step After]]];rewrite Run in Step;injection Step as Equal Same Packet;subst out target;exact After.
Qed.
Theorem loop_success:0<parts->forall rest states refs k i c fe pend next stored installed,
 k+length rest=length ds->S.Ready mode fuel pins ds hash parts k states refs->
 C.loop mode fuel pins ds hash parts owner states refs rest k i c fe pend=Some(next,stored,O.Verdict(inr installed))->
 P.Ready mode fuel pins ds hash parts(length ds)next.
Proof.
 intro Parts;induction rest as[|d rest IH];intros states refs k i c fe pend next stored installed Bound Ready Run.
 - injection Run as Equal _ _;subst next;cbn[length]in Bound;replace(length ds)with k by lia;exact(proj1 Ready).
 - cbn[C.loop]in Run;destruct(nth_error(C.vis ds hash parts)k)as[v|];[|discriminate];destruct(v=?c);[|discriminate].
   destruct(S.step mode fuel pins ds hash parts owner states refs k)as[[[out target][[index result]good]]|]eqn:Step;[|discriminate].
   assert(After:S.Ready mode fuel pins ds hash parts(S k)out target).
   {apply(advanced k states refs out target((index,result),good)Parts);[cbn[length]in Bound;lia|exact Ready|exact Step]. }
   destruct(index=?k);[|discriminate];destruct good.
   + destruct result as[error|[[L Q]vg]];[discriminate|].
     eapply IH;[|exact After|exact Run];cbn[length]in Bound;lia.
   + destruct(SourcePins.andPinOk d);[discriminate|].
     destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d);discriminate.
Qed.
Theorem success states refs installed:0<parts->
 C.run mode fuel pins ds hash parts owner=Some(states,refs,O.Verdict(inr installed))->
 P.Ready mode fuel pins ds hash parts(length ds)states.
Proof. intros Parts Run;eapply loop_success;[exact Parts| |apply S.initial_ready|exact Run];lia. Qed.
Theorem readable states refs installed:0<parts->
 C.run mode fuel pins ds hash parts owner=Some(states,refs,O.Verdict(inr installed))->
 Forall(fun state=>exists value,V.read state=Some value)states.
Proof.
 intros Parts Run;destruct(success states refs installed Parts Run)as[Size[Prefix[Settled Future]]].
 rewrite Forall_forall;intros state Member;apply In_nth_error in Member;destruct Member as[k At].
 assert(Inside:k<length ds)by(rewrite<-Size;apply nth_error_Some;rewrite At;discriminate).
 destruct(Settled k Inside)as[out[value[Found Read]]];rewrite At in Found;injection Found as Equal;subst out;exists value;exact Read.
Qed.
End Program.
End SourceDiagnosticSelfCommitSettled.
Print Assumptions SourceDiagnosticSelfCommitSettled.readable.
