(** A depsWorker call executes the actual claim protocol and terminates
    after its remaining fine chunks plus the final absent-array read.
    This call-boundary theorem supplies a concrete run, including the
    source's append accumulator, rather than a fuel-sufficiency premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceDependencyFineClaims SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineWorker.
Module C:=SourceDependencyFineClaims.
Module R:=SourceSchedulerCountCalls.
Section Worker.
Context(Payload Value:Type)(compute:Payload->Value)(fine:list Payload)(owner:nat).
Fixpoint drive fuel ref(acc:list(nat*Value)):=match fuel with
 |0=>None
 |S fuel=>match C.run owner ref with
   |Some(next,inr index)=>match nth_error fine index with
     |None=>Some(next,acc)
     |Some item=>drive fuel next(acc++[(index,compute item)])end
   |_=>None end end.
Inductive Runs:R.Ref->list(nat*Value)->R.Ref->list(nat*Value)->Prop:=
 |done:forall ref acc out index,C.run owner ref=Some(out,inr index)->nth_error fine index=None->Runs ref acc out acc
 |more:forall ref acc next index item out receipts,
   C.run owner ref=Some(next,inr index)->nth_error fine index=Some item->
   Runs next(acc++[(index,compute item)])out receipts->Runs ref acc out receipts.
Fixpoint entries start(xs:list Payload):list(nat*Value):=match xs with
 |[]=>[]|item::rest=>(start,compute item)::entries(S start)rest end.
Lemma entry_keys xs:forall start,map fst(entries start xs)=seq start(length xs).
Proof. induction xs;intro start;[reflexivity|cbn[entries map length seq];rewrite IHxs;reflexivity]. Qed.
Definition computed fallback index:=match nth_error fine index with Some item=>compute item|None=>fallback end.
Theorem receipt_values fallback ref acc out receipts:Runs ref acc out receipts->
 Forall(fun receipt=>snd receipt=computed fallback(fst receipt))acc->
 Forall(fun receipt=>snd receipt=computed fallback(fst receipt))receipts.
Proof.
 intro Trace;induction Trace as[ref acc out index Call Absent|ref acc next index item out receipts Call At Rest IH];intro Before.
 - exact Before.
 - apply IH;apply Forall_app;split;[exact Before|constructor;[|constructor]].
   cbn[fst snd];unfold computed;rewrite At;reflexivity.
Qed.
Lemma suffix_some A(xs:list A):forall index x,nth_error xs index=Some x->skipn index xs=x::skipn(S index)xs.
Proof.
 induction xs as[|head rest IH];intros[|index]x At;try discriminate.
 - cbn[nth_error]in At;injection At as Same;subst x;reflexivity.
 - cbn[nth_error skipn]in *;apply IH;exact At.
Qed.
Lemma suffix_none A(xs:list A)index:nth_error xs index=None->skipn index xs=[].
Proof. intro Absent;apply skipn_all2;apply nth_error_None;exact Absent. Qed.
Theorem complete_fuel fuel:forall cursor ref acc,length fine-cursor<fuel->R.Ready cursor ref->exists out,
 drive fuel ref acc=Some(out,acc++entries cursor(skipn cursor fine)) /\
 Runs ref acc out(acc++entries cursor(skipn cursor fine)) /\ R.Ready(S(Nat.max(length fine)cursor))out.
Proof.
 induction fuel as[|fuel IH];intros cursor ref acc Enough Ready;[lia|].
 destruct(C.complete owner cursor ref Ready)as[next[Call NextReady]].
 destruct(nth_error fine cursor)as[item|]eqn:At.
 - assert(Inside:cursor<length fine)by(apply nth_error_Some;rewrite At;discriminate).
   destruct(IH(S cursor)next(acc++[(cursor,compute item)])ltac:(lia)NextReady)as[out[Run[Trace Final]]].
   rewrite Nat.max_l in Final by lia.
   exists out;rewrite(suffix_some _ fine cursor item At);cbn[entries];rewrite Nat.max_l by lia.
   assert(Shape:(acc++[(cursor,compute item)])++entries(S cursor)(skipn(S cursor)fine)=
    acc++(cursor,compute item)::entries(S cursor)(skipn(S cursor)fine))by(rewrite<-app_assoc;reflexivity).
   rewrite Shape in Run,Trace;split.
   + cbn[drive];rewrite Call,At;exact Run.
   + split;[eapply more;[exact Call|exact At|exact Trace]|exact Final].
 - assert(Outside:length fine<=cursor)by(apply nth_error_None;exact At).
   rewrite(suffix_none _ fine cursor At);cbn[entries];rewrite app_nil_r,Nat.max_r by exact Outside.
   exists next;split;[cbn[drive];rewrite Call,At;reflexivity|split;[eapply done;[exact Call|exact At]|exact NextReady]].
Qed.
Theorem complete cursor ref acc:R.Ready cursor ref->exists out,
 drive(S(length fine-cursor))ref acc=Some(out,acc++entries cursor(skipn cursor fine)) /\
 Runs ref acc out(acc++entries cursor(skipn cursor fine)) /\ R.Ready(S(Nat.max(length fine)cursor))out.
Proof. intro Ready;apply complete_fuel;[lia|exact Ready]. Qed.
End Worker.
End SourceDependencyFineWorker.
Print Assumptions SourceDependencyFineWorker.complete.
