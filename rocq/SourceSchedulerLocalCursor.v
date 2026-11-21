(** Concurrent source cursor claims allocate disjoint worker-local
    suffixes. Their subsequent lo := lo+1 steps consume each record at
    most once. Cursor take/put steps can overlap across workers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefRestrictedHistory
 SourceSchedulerCursorCalls SourceSchedulerBlockOwnership.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerLocalCursor.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceTypedRefRestrictedHistory.
Module C:=SourceSchedulerCursorCalls.
Module B:=SourceSchedulerBlockOwnership.
Record State:=mkState{reference:P.State nat nat;blocks:B.Blocks;used:list nat}.
Definition initial:=mkState(P.initial 0)(fun _=>(0,0))[].
Definition invoked s raw:=mkState raw(blocks s)(used s).
Definition ticked s raw event:=match event with
 |P.Modify owner _ lo hi=>mkState raw(B.replace(blocks s)owner(lo,hi))(used s)
 |_=>invoked s raw end.
Definition consume owner s:=let '(lo,hi):=blocks s owner in
 if lo<?hi then Some(mkState(reference s)(B.replace(blocks s)owner(S lo,hi))(lo::used s),lo)else None.
Definition skip owner s:=let '(lo,hi):=blocks s owner in
 mkState(reference s)(B.replace(blocks s)owner(S lo,hi))(used s).
Definition Valid n s:=exists frontier,P.Good frontier(reference s) /\ R.Safe(C.claim n)(reference s) /\
 frontier<=n /\ B.Own frontier(used s)(blocks s).
Theorem called n s owner raw:Valid n s->
 H.invoke nat nat owner(H.ModifyGet(C.claim n))(reference s)=Some raw->Valid n(invoked s raw).
Proof.
 intros[frontier[Good[Safe[Bound Own]]]]Run;exists frontier;cbn[invoked reference blocks used].
 split;[eapply H.invoke_valid;[exact Good|exact Run]|split].
 - eapply R.invoked with(op:=H.ModifyGet(C.claim n));[exact Safe|reflexivity|exact Run].
 - split;assumption.
Qed.
Theorem tick n s owner raw event:Valid n s->P.tick owner(reference s)=Some(raw,event)->Valid n(ticked s raw event).
Proof.
 intros[frontier[Good[Safe[Bound Own]]]]Run.
 destruct(P.refinement nat nat frontier(reference s)owner raw event Good Run)as[next[Observed NextGood]].
 destruct(R.tick_safe(C.claim n)(reference s)owner raw event Safe Run)as[NextSafe Allowed].
 destruct event as[|who value|who old answer value|who old value];cbn[P.Observe R.AllowedEvent]in Observed,Allowed.
 - subst next;exists frontier;cbn[ticked invoked reference blocks used];split;[exact NextGood|split;[exact NextSafe|split;assumption]].
 - destruct Observed as[Read Next];subst next;exists frontier;cbn[ticked invoked reference blocks used];split;[exact NextGood|split;[exact NextSafe|split;assumption]].
 - destruct Observed as[Old Next];subst old next;unfold C.claim in Allowed;injection Allowed as Answer Value;subst answer value.
   exists(C.next n frontier);cbn[ticked reference blocks used];split;[exact NextGood|split;[exact NextSafe|split]].
   + exact(proj2(C.bounds n frontier Bound)).
   + apply B.allocated;[exact Own|exact(proj1(C.bounds n frontier Bound))].
 - contradiction.
Qed.
Theorem taken n s owner out key:Valid n s->consume owner s=Some(out,key)->
 Valid n out /\ key<n /\ ~In key(used s) /\ used out=key::used s.
Proof.
 intros[frontier[Good[Safe[Bound Own]]]]Run;unfold consume in Run.
 destruct(blocks s owner)as[lo hi]eqn:At;destruct(lo<?hi)eqn:Test;[|discriminate].
 apply Nat.ltb_lt in Test;injection Run as Out Key;subst out key.
 assert(Inside:B.inside(blocks s owner)lo)by(rewrite At;unfold B.inside;cbn;lia).
 destruct Own as[Unique[Bounds Active]];destruct(Active owner lo Inside)as[LoBound[Fresh Sole]].
 split.
 - exists frontier;cbn[reference blocks used];split;[exact Good|split;[exact Safe|split;[exact Bound|]]].
   apply B.advanced;[split;[exact Unique|split;assumption]|exact At|exact Test].
 - split;[lia|split;[exact Fresh|reflexivity]].
Qed.
Theorem skipped n s owner:Valid n s->snd(blocks s owner)<=fst(blocks s owner)->Valid n(skip owner s).
Proof.
 intros[frontier[Good[Safe[Bound Own]]]]Empty;unfold skip;destruct(blocks s owner)as[lo hi]eqn:At.
 exists frontier;cbn[reference blocks used];split;[exact Good|split;[exact Safe|split;[exact Bound|]]].
 apply B.skipped;[exact Own|exact At|exact Empty].
Qed.
Inductive Step n:State->State->Prop:=
 |call:forall s owner raw,H.invoke nat nat owner(H.ModifyGet(C.claim n))(reference s)=Some raw->Step n s(invoked s raw)
 |advance:forall s owner raw event,P.tick owner(reference s)=Some(raw,event)->Step n s(ticked s raw event)
 |local:forall s owner out key,consume owner s=Some(out,key)->Step n s out
 |empty:forall s owner,snd(blocks s owner)<=fst(blocks s owner)->Step n s(skip owner s).
Inductive Runs n:State->State->Prop:=
 |done:forall s,Runs n s s
 |more:forall s mid out,Step n s mid->Runs n mid out->Runs n s out.
Theorem preserved n s out:Runs n s out->Valid n s->Valid n out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intro Before;[exact Before|].
 apply IH;destruct First.
 - eapply called;eassumption.
 - eapply tick;eassumption.
 - exact(proj1(taken _ _ _ _ _ Before H)).
 - apply skipped;assumption.
Qed.
Theorem initialized n:Valid n initial.
Proof. exists 0;split;[apply P.initial_good|split;[intro;exact I|split;[lia|apply B.initial]]]. Qed.
Theorem unique n out:Runs n initial out->NoDup(used out) /\ Forall(fun key=>key<n)(used out).
Proof.
 intro Run;destruct(preserved n initial out Run(initialized n))as[frontier[Good[Safe[Bound[Unique[Bounds Active]]]]]].
 split;[exact Unique|rewrite Forall_forall in Bounds|-*;intros key Member;pose proof(Bounds key Member);lia].
Qed.
End SourceSchedulerLocalCursor.
Print Assumptions SourceSchedulerLocalCursor.unique.
