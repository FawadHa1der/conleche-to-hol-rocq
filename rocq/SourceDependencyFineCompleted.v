(** Joining all fine workers supplies the result collector's coverage
    premise. Every fine chunk occurs in returned accumulators, with its
    computed payload, even when claim/compute phases interleave. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyFineTasks SourceDependencyFineOccupancy
 SourceDependencyFineInvariant SourceDependencyFinePreservation SourceDependencyFineResults
 SourceDependencyFineClaims SourcePredictionCoverage ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineCompleted.
Module T:=SourceDependencyFineTasks.
Module O:=SourceDependencyFineOccupancy.
Module I:=SourceDependencyFineInvariant.
Module P:=SourceDependencyFinePreservation.
Module F:=SourceDependencyFineResults.
Lemma count_member xs key:0<count_occ Nat.eq_dec xs key->In key xs.
Proof.
 induction xs as[|head rest IH];cbn[count_occ];intro Positive;[lia|].
 destruct(Nat.eq_dec head key)as[->|Different];[left;reflexivity|right;apply IH;exact Positive].
Qed.
Lemma mapped_values A B(f:A->B)(default:B)xs:
 map(fun i=>match nth_error xs i with Some x=>f x|None=>default end)(seq 0(length xs))=map f xs.
Proof.
 induction xs as[|head rest IH];[reflexivity|cbn[length seq map nth_error]].
 rewrite SourcePredictionCoverage.sequence_succ,map_map;f_equal;exact IH.
Qed.
Section Tasks.
Context(Payload Value:Type)(fine:list Payload)(compute:Payload->Value).
Local Abbreviation Good:=(I.Good Payload Value fine compute).
Lemma step_size s action out:T.step Payload Value fine compute action s=Some out->
 length(T.workers Payload Value out)=length(T.workers Payload Value s).
Proof.
 intro Run;destruct action as[w|w];cbn[T.step]in Run.
 - unfold T.claim in Run;destruct(nth_error(T.workers Payload Value s)w)as[worker|];[|discriminate].
   destruct(T.phase Payload Value worker);try discriminate.
   destruct(SourceDependencyFineClaims.run w(T.counter Payload Value s))as[[ref answer]|];[|discriminate].
   destruct answer as[value|index];[discriminate|];destruct(nth_error fine index);
   injection Run as Equal;subst out;cbn[T.replace T.workers];apply ExportRoundsSet.size.
 - unfold T.compute in Run;destruct(nth_error(T.workers Payload Value s)w)as[worker|];[|discriminate].
   destruct(T.phase Payload Value worker);try discriminate.
   injection Run as Equal;subst out;cbn[T.replace T.workers];apply ExportRoundsSet.size.
Qed.
Theorem size s out:T.Runs Payload Value fine compute s out->length(T.workers Payload Value out)=length(T.workers Payload Value s).
Proof.
 intro Trace;induction Trace as[s|s action mid out First Rest IH];[reflexivity|rewrite IH;apply(step_size s action mid First)].
Qed.
Lemma done_workers s:T.finished Payload Value s=true->
 Forall(fun worker=>T.phase Payload Value worker=T.Done)(T.workers Payload Value s).
Proof.
 intro Finished;unfold T.finished in Finished;rewrite forallb_forall in Finished;rewrite Forall_forall.
 intros worker Member;pose proof(Finished worker Member)as Done;destruct(T.phase Payload Value worker);try discriminate;reflexivity.
Qed.
Theorem joined cursor s:Good cursor s->0<length(T.workers Payload Value s)->T.finished Payload Value s=true->
 length fine<=cursor /\
 Forall(I.Receipt Payload Value fine compute)(T.gathered Payload Value s) /\
 (forall key,key<length fine->In key(map fst(T.gathered Payload Value s))).
Proof.
 intros[Ready[Workers[Covered Halted]]]Nonempty Finished.
 pose proof(done_workers s Finished)as Done.
 assert(Exhausted:length fine<=cursor).
 {destruct(T.workers Payload Value s)as[|head rest]eqn:Ws;[cbn[length]in Nonempty;lia|].
  inversion Halted as[|h hs Bound Tail];subst h hs.
  inversion Done as[|h hs Phase Rest];subst h hs;apply Bound;exact Phase. }
 split;[exact Exhausted|split].
 - rewrite Forall_forall;intros receipt Member;unfold T.gathered in Member;apply in_concat in Member as[receipts[Group Present]].
   apply in_map_iff in Group as[worker[<- InWorkers]].
   rewrite Forall_forall in Workers;pose proof(Workers worker InWorkers)as[Values Held].
   rewrite Forall_forall in Values;exact(Values receipt Present).
 - intros key Inside;apply count_member.
   unfold T.gathered;rewrite<-(O.finished Payload Value key(T.workers Payload Value s)Done).
   unfold O.total;rewrite(Covered key Inside);assert(Before:(key<?cursor)=true)by(apply Nat.ltb_lt;lia);rewrite Before;lia.
Qed.
Definition result fallback index:=match nth_error fine index with Some item=>compute item|None=>fallback end.
Theorem complete jobs s(fallback:Value):0<jobs->T.Runs Payload Value fine compute(T.initial Payload Value jobs)s->T.finished Payload Value s=true->
 F.run Value(length fine)(T.gathered Payload Value s)=map Some(map compute fine).
Proof.
 intros Jobs Trace Finished;destruct(P.initialized Payload Value fine compute jobs s Trace)as[cursor Valid].
 assert(Nonempty:0<length(T.workers Payload Value s)).
 {rewrite(size _ _ Trace);cbn[T.initial T.workers];rewrite repeat_length;exact Jobs. }
 destruct(joined cursor s Valid Nonempty Finished)as[Exhausted[Values Covered]].
 rewrite(F.complete Value(result fallback)(length fine)(T.gathered Payload Value s)).
 - unfold result;rewrite mapped_values;reflexivity.
 - unfold F.Valid;eapply Forall_impl;[|exact Values].
   intros[index value][item[At Equal]];cbn[fst snd]in *;unfold result;rewrite At;exact Equal.
 - exact Covered.
Qed.
Theorem all jobs s:0<jobs->T.Runs Payload Value fine compute(T.initial Payload Value jobs)s->T.finished Payload Value s=true->
 F.run Value(length fine)(T.gathered Payload Value s)=map Some(map compute fine).
Proof.
 intros Jobs Trace Finished;destruct fine as[|head rest]eqn:Fine.
 - cbn[length map];apply length_zero_iff_nil;unfold F.run;rewrite F.size,repeat_length;reflexivity.
 - pose proof(complete jobs s(compute head))as Previous;rewrite Fine in Previous;exact(Previous Jobs Trace Finished).
Qed.
End Tasks.
End SourceDependencyFineCompleted.
Print Assumptions SourceDependencyFineCompleted.complete.
Print Assumptions SourceDependencyFineCompleted.all.
