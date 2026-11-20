(** Spawning and waiting retain task identity; previously joined results
    cannot change while another concrete worker advances. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolReferenceWorkerFrames SourceDiagnosticPoolReferences.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolTaskInvariant.
Import SourceDiagnosticPoolTasks.
Lemma prefix_at B(n:nat):forall(xs:list B)j,j<n->nth_error(firstn n xs)j=nth_error xs j.
Proof. induction n;intros xs j Bound;[lia|destruct xs;destruct j;cbn[firstn nth_error];try reflexivity;apply IHn;lia]. Qed.
Lemma prefix_next B(xs:list B):forall n t,nth_error xs n=Some t->firstn(S n)xs=firstn n xs++[t].
Proof.
 induction xs as[|x xs IH];intros[|n]t At;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst t;reflexivity.
 - cbn[nth_error]in At;cbn[firstn app];f_equal;apply IH;exact At.
Qed.
Theorem initial count n:Good(initial count n).
Proof.
 unfold Good,SourceDiagnosticPoolTasks.initial;cbn[pool spawned waiting joined gathered];repeat split;try lia;try discriminate;reflexivity.
Qed.
Theorem spawn s out:Good s->SourceDiagnosticPoolTasks.spawn s=Some out->Good out.
Proof.
 intros[Bound[Full[Joined[NotWaiting[Done Gather]]]]]Run;unfold SourceDiagnosticPoolTasks.spawn in Run.
 destruct(waiting s)eqn:Waiting;[discriminate|].
 pose proof(NotWaiting eq_refl)as Zero.
 destruct(spawned s<?length(P.workers(pool s)))eqn:Room;inversion Run;subst out;
 unfold Good;cbn[pool spawned waiting joined gathered];repeat split;try assumption;try discriminate;try(intro;assumption).
 - apply Nat.ltb_lt in Room;lia.
 - lia.
 - apply Nat.ltb_ge in Room;lia.
Qed.
Theorem wait s out:Good s->SourceDiagnosticPoolTasks.wait s=Some out->Good out.
Proof.
 intros[Bound[Full[Joined[NotWaiting[Done Gather]]]]]Run;unfold SourceDiagnosticPoolTasks.wait in Run.
 destruct(waiting s)eqn:Waiting;[|discriminate].
 destruct(nth_error(P.workers(pool s))(joined s))as[t|]eqn:At;[|discriminate].
 destruct(P.done t)eqn:Finished;[|discriminate];inversion Run;subst out.
 assert(Inside:joined s<length(P.workers(pool s)))by(apply nth_error_Some;rewrite At;discriminate).
 unfold Good;cbn[pool spawned waiting joined gathered];repeat split;try assumption;try discriminate.
 - rewrite(Full eq_refl);lia.
 - intros j u Before Lookup;destruct(Nat.eq_dec j(joined s))as[->|Different].
   + rewrite At in Lookup;injection Lookup;intro;subst u;exact Finished.
   + apply Done with(j:=j);[lia|exact Lookup].
 - rewrite(prefix_next _ _ _ _ At),map_app,rev_app_distr,Gather;reflexivity.
Qed.
Theorem advance mode fe pcs w s out:Good s->SourceDiagnosticPoolTasks.advance mode fe pcs w s=Some out->Good out.
Proof.
 intros[Bound[Full[Joined[NotWaiting[Done Gather]]]]]Run;unfold SourceDiagnosticPoolTasks.advance in Run.
 destruct(w<?spawned s);[|discriminate];destruct(P.tick mode fe pcs w(pool s))as[p|]eqn:Tick;[|discriminate].
 inversion Run;subst out.
 pose proof(SourceDiagnosticPoolReferenceWorkerFrames.size mode fe pcs(pool s)w p Tick)as Size.
 pose proof(SourceDiagnosticPoolReferenceWorkerFrames.prefix mode fe pcs(pool s)w p(joined s)Done Tick)as Prefix.
 unfold Good,withPool;cbn[pool spawned waiting joined gathered];rewrite Size;repeat split;try assumption.
 - intros j t Before At;apply Done with(j:=j);[exact Before|].
   rewrite <-(prefix_at _ (joined s) (P.workers(pool s))j Before),<-Prefix,prefix_at by exact Before;exact At.
 - rewrite Prefix;exact Gather.
Qed.
Theorem step mode fe pcs action s out:Good s->SourceDiagnosticPoolTasks.step mode fe pcs action s=Some out->Good out.
Proof. destruct action;[apply spawn|apply wait|apply advance]. Qed.
Theorem runs mode fe pcs s out:Runs mode fe pcs s out->Good s->Good out.
Proof. intro Trace;induction Trace;intro Valid;[exact Valid|apply IHTrace;eapply step;eauto]. Qed.
End SourceDiagnosticPoolTaskInvariant.
Print Assumptions SourceDiagnosticPoolTaskInvariant.runs.
