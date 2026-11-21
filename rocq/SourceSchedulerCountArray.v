(** Source decCount's array lookup and actual reference update refine a
    computed Nat-array decrement. An out-of-range lookup returns false
    and leaves every reference unchanged, exactly as the source does. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceSchedulerCountCalls SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCountArray.
Module C:=SourceSchedulerCountCalls.
Definition Ready:=Forall2 C.Ready.
Definition initial counts:list C.Ref:=map SourceTypedRefProtocol.initial counts.
Definition drop counts k:=match nth_error counts k with
 |None=>(counts,false)|Some value=>(ExportRoundsSet.set nat counts k(value-1),(value-1)=?0)end.
Definition run owner refs k:=match nth_error refs k with
 |None=>Some(refs,false)|Some ref=>match C.run owner ref with
  |None=>None|Some(out,ready)=>Some(ExportRoundsSet.set C.Ref refs k out,ready)end end.
Theorem initial_ready counts:Ready counts(initial counts).
Proof. induction counts;cbn[initial map];constructor;[apply C.initial|exact IHcounts]. Qed.
Lemma lookup counts refs:Ready counts refs->forall k,
 match nth_error counts k,nth_error refs k with
 |Some value,Some ref=>C.Ready value ref|None,None=>True|_,_=>False end.
Proof.
 intro All;induction All;intro k.
 - rewrite !nth_error_nil;exact I.
 - destruct k;cbn[nth_error];[exact H|apply IHAll].
Qed.
Lemma update counts refs k value ref:Ready counts refs->C.Ready value ref->
 Ready(ExportRoundsSet.set nat counts k value)(ExportRoundsSet.set C.Ref refs k ref).
Proof.
 intros All Valid;revert k;induction All;intro k;[constructor|].
 destruct k;cbn[ExportRoundsSet.set];constructor.
 - exact Valid.
 - exact All.
 - exact H.
 - apply IHAll.
Qed.
Theorem complete owner counts refs k:Ready counts refs->exists out,
 run owner refs k=Some(out,snd(drop counts k)) /\ Ready(fst(drop counts k))out.
Proof.
 intro All;pose proof(lookup counts refs All k)as At;unfold run,drop.
 destruct(nth_error counts k)as[value|],(nth_error refs k)as[ref|];try contradiction.
 - destruct(C.complete owner value ref At)as[next[Call Valid]];rewrite Call.
   exists(ExportRoundsSet.set C.Ref refs k next);split;[reflexivity|apply update;assumption].
 - exists refs;split;[reflexivity|exact All].
Qed.
End SourceSchedulerCountArray.
Print Assumptions SourceSchedulerCountArray.complete.
