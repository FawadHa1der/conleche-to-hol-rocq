(** Construct the actual ordered spawn prefix and lift concrete worker
    execution into task steps with the corresponding spawned handles. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceWorkerFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolTaskSpawn.
Import SourceDiagnosticPoolTasks.
Definition starting p i:=mkState p i false 0[].
Definition ready p:=mkState p(length(P.workers p))true 0[].
Theorem spawn_to mode fe pcs fuel:forall p i,i<=length(P.workers p)->length(P.workers p)-i<fuel->
 Runs mode fe pcs(starting p i)(ready p).
Proof.
 induction fuel;intros p i Inside Fuel;[lia|].
 destruct(i<?length(P.workers p))eqn:Room.
 - apply Nat.ltb_lt in Room;eapply more with(action:=Spawn)(mid:=starting p(S i)).
   + unfold step,spawn,starting;cbn[waiting spawned pool joined gathered];apply Nat.ltb_lt in Room;rewrite Room;reflexivity.
   + apply IHfuel;lia.
 - apply Nat.ltb_ge in Room;assert(Equal:i=length(P.workers p))by lia;subst i.
   eapply more with(action:=Spawn);[|constructor].
   unfold step,spawn,starting,ready;cbn[waiting spawned pool joined gathered];rewrite Nat.ltb_irrefl;reflexivity.
Qed.
Theorem spawned mode fe pcs count n:Runs mode fe pcs(initial count n)(ready(P.initial count n)).
Proof.
 apply(spawn_to mode fe pcs(S(length(P.workers(P.initial count n)))));lia.
Qed.
Lemma advance mode fe pcs p w out:P.tick mode fe pcs w p=Some out->
 step mode fe pcs(Advance w)(ready p)=Some(ready out).
Proof.
 intro Tick;destruct(SourceDiagnosticPoolReferenceWorkerFrames.selected mode fe pcs p w out Tick)as[t[At _]].
 assert(Inside:w<length(P.workers p))by(apply nth_error_Some;rewrite At;discriminate).
 unfold step,SourceDiagnosticPoolTasks.advance,ready;cbn[SourceDiagnosticPoolTasks.spawned pool];apply Nat.ltb_lt in Inside.
 rewrite Inside,Tick.
 cbn[option_map withPool SourceDiagnosticPoolTasks.spawned waiting joined gathered];rewrite(SourceDiagnosticPoolReferenceWorkerFrames.size mode fe pcs p w out Tick);reflexivity.
Qed.
Theorem workers mode fe pcs p out:P.Runs mode fe pcs p out->Runs mode fe pcs(ready p)(ready out).
Proof. intro Trace;induction Trace;[constructor|eapply more;[apply advance;exact H|exact IHTrace]]. Qed.
Lemma trans mode fe pcs s mid out:Runs mode fe pcs s mid->Runs mode fe pcs mid out->Runs mode fe pcs s out.
Proof. intro Trace;induction Trace;intro Last;[exact Last|eapply more;eauto]. Qed.
End SourceDiagnosticPoolTaskSpawn.
Print Assumptions SourceDiagnosticPoolTaskSpawn.spawned.
Print Assumptions SourceDiagnosticPoolTaskSpawn.workers.
