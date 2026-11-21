(** A release walk advances its actual dependency index once per executed
    decCount call. Interleaving other walks cannot repeat an index of
    this frame. Actual reference values and replies remain in the step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerCountCalls SourceSchedulerCountArray SourceArrayReadRange.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseTraversal.
Module Ref:=SourceSchedulerCountCalls.
Module C:=SourceSchedulerCountArray.
Module R:=SourceArrayReadRange.
Record Frame:=mkFrame{dependencies:list nat;position:nat;newly:list nat}.
Definition initial deps:=mkFrame deps 0[].
Definition tick owner refs frame:=match nth_error(dependencies frame)(position frame)with
 |None=>Some(refs,frame,None)
 |Some key=>match C.run owner refs key with
   |None=>None|Some(out,ready)=>Some(out,mkFrame(dependencies frame)(S(position frame))
     (if ready then newly frame++[key]else newly frame),Some key)end end.
Theorem step_spec owner refs frame out next key:tick owner refs frame=Some(out,next,Some key)->
 dependencies next=dependencies frame /\ position next=S(position frame) /\
 nth_error(dependencies frame)(position frame)=Some key.
Proof.
 unfold tick;destruct(nth_error(dependencies frame)(position frame))as[value|]eqn:At;[|discriminate].
 destruct(C.run owner refs value)as[[last ready]|]eqn:Call;[|discriminate].
 intro Run;injection Run as Out Next Key;subst out next value;cbn[dependencies position];repeat split;assumption||reflexivity.
Qed.
Inductive Runs:Frame->list Ref.Ref->list nat->Frame->list Ref.Ref->Prop:=
 |done:forall frame refs,Runs frame refs[]frame refs
 |more:forall frame refs owner next after key rest out final,
   tick owner refs frame=Some(after,next,Some key)->Runs next after rest out final->Runs frame refs(key::rest)out final.
Theorem source_reads frame refs consumed out final:Runs frame refs consumed out final->
 dependencies out=dependencies frame /\ R.Reads nat(dependencies frame)(position frame)consumed(position out).
Proof.
 intro Run;induction Run as[frame refs|frame refs owner next after key rest out final First Tail IH].
 - split;[reflexivity|constructor].
 - destruct(step_spec owner refs frame after next key First)as[Source[Position Read]].
   destruct IH as[Same Reads];split;[rewrite Same;exact Source|].
   rewrite Source,Position in Reads;eapply R.more;[exact Read|exact Reads].
Qed.
Theorem distinct frame refs consumed out final:NoDup(dependencies frame)->Runs frame refs consumed out final->NoDup consumed.
Proof.
 intros Unique Run;destruct(source_reads _ _ _ _ _ Run)as[Same Reads];eapply R.distinct;[exact Unique|exact Reads].
Qed.
Theorem exact_interval frame refs consumed out final:Runs frame refs consumed out final->
 consumed=firstn(position out-position frame)(skipn(position frame)(dependencies frame)).
Proof. intro Run;destruct(source_reads _ _ _ _ _ Run)as[Same Reads];eapply R.exact;exact Reads. Qed.
End SourceSchedulerReleaseTraversal.
Print Assumptions SourceSchedulerReleaseTraversal.distinct.
Print Assumptions SourceSchedulerReleaseTraversal.exact_interval.
