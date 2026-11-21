(** Reference calls, actual releases and worker delivery steps share a
    reply mailbox; delivery is a stutter in the counter history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceSchedulerReplyMailbox SourceSchedulerReplyPreservation
 SourceSchedulerCountHistory SourceSchedulerCountReplies SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReplySteps.
Import SourceSchedulerReplyMailbox.
Definition emit(X:Type)(event:option X)(events:list X):=match event with Some e=>e::events|None=>events end.
Definition replies(event:option(SourceTypedRefProtocol.Event nat nat)):=match event with
 |Some(SourceTypedRefProtocol.Modify _ _ value _)=>[value=?0]|_=>[]end.
Definition indices(receipt:option(nat*bool)):=match receipt with Some(key,_)=>[key]|None=>[]end.
Inductive Step:State->option(SourceTypedRefProtocol.Event nat nat)->option(nat*bool)->State->Prop:=
 |call:forall s owner modify out,invoke owner modify s=Some out->Step s(Some SourceTypedRefProtocol.Silent)None out
 |tick:forall s owner out event,advance owner s=Some(out,event)->Step s(Some event)None out
 |receive:forall s owner out key ready,take owner s=Some(out,(key,ready))->Step s None(Some(key,ready))out.
Inductive Runs:State->list(SourceTypedRefProtocol.Event nat nat)->list(nat*bool)->State->Prop:=
 |done:forall s,Runs s[][]s
 |more:forall s event receipt mid events receipts out,Step s event receipt mid->Runs mid events receipts out->
   Runs s(emit _ event events)(emit _ receipt receipts)out.
Theorem invariant s event receipt out:Valid s->Step s event receipt out->Valid out.
Proof.
 intros Before Run;destruct Run as[s owner modify out Call|s owner out event Tick|s owner out key ready Take].
 - unfold invoke in Call;destruct(SourceTypedRefHistory.invoke nat nat owner(request modify)(reference s))as[raw|]eqn:Actual;[|discriminate].
   injection Call as Out;subst out;eapply SourceSchedulerReplyPreservation.invoked;eassumption.
 - unfold advance in Tick;destruct(SourceTypedRefProtocol.tick owner(reference s))as[[raw ev]|]eqn:Actual;[|discriminate].
   injection Tick as Out Event;subst out event;eapply SourceSchedulerReplyPreservation.advanced;eassumption.
 - exact(proj1(SourceSchedulerReplyPreservation.taken s owner out key ready Before Take)).
Qed.
Theorem projection s event receipt out:Step s event receipt out->
 match event with Some ev=>SourceSchedulerCountHistory.Step(reference s)ev(reference out)|None=>reference s=reference out end.
Proof.
 intro Run;destruct Run as[s owner modify out Call|s owner out event Tick|s owner out key ready Take].
 - unfold invoke in Call;destruct(SourceTypedRefHistory.invoke nat nat owner(request modify)(reference s))as[raw|]eqn:Actual;[|discriminate].
   injection Call as Out;subst out;cbn[called reference];eapply SourceSchedulerCountHistory.call with(op:=request modify).
   + destruct modify;reflexivity||exact I.
   + exact Actual.
 - unfold advance in Tick;destruct(SourceTypedRefProtocol.tick owner(reference s))as[[raw ev]|]eqn:Actual;[|discriminate].
   injection Tick as Out Event;subst out event;destruct ev;cbn[observed reference];eapply SourceSchedulerCountHistory.advance;exact Actual.
 - unfold take in Take;destruct(slots s owner)as[lo hi];destruct(lo<?hi);[|discriminate].
   destruct(SourceTypedRefProtocol.threads(reference s)owner)as[| |f|v copied|f v|value|v];try discriminate;
   destruct value;try discriminate;injection Take as Out Key Ready;subst out;reflexivity.
Qed.
Theorem outputs s event receipt out:Step s event receipt out->
 answers out=answers s++replies event /\ delivered out=indices receipt++delivered s.
Proof.
 intro Run;destruct Run as[s owner modify out Call|s owner out event Tick|s owner out key ready Take].
 - unfold invoke in Call;destruct(SourceTypedRefHistory.invoke nat nat owner(request modify)(reference s));[|discriminate].
   injection Call as Out;subst out;cbn[called answers delivered replies indices app];rewrite app_nil_r;split;reflexivity.
 - unfold advance in Tick;destruct(SourceTypedRefProtocol.tick owner(reference s))as[[raw ev]|];[|discriminate].
   injection Tick as Out Event;subst out event;destruct ev;cbn[observed answers delivered replies indices app];try rewrite app_nil_r;split;reflexivity.
 - unfold take in Take;destruct(slots s owner)as[lo hi];destruct(lo<?hi);[|discriminate].
   destruct(SourceTypedRefProtocol.threads(reference s)owner)as[| |f|v copied|f v|value|v];try discriminate;
   destruct value;try discriminate;injection Take as Out Key Ready;subst out key ready;
   cbn[answers delivered replies indices app];rewrite app_nil_r;split;reflexivity.
Qed.
Theorem receipt_supported s event receipt out:Valid s->Step s event receipt out->
 forall key ready,receipt=Some(key,ready)->nth_error(answers s)key=Some ready.
Proof.
 intros Before Run;destruct Run as[s owner modify out Call|s owner out event Tick|s owner out key ready Take];
 intros index value Equal;try discriminate.
 injection Equal as Key Ready;subst index value;exact(proj1(proj2(SourceSchedulerReplyPreservation.taken s owner out key ready Before Take))).
Qed.
Theorem answer_events event events:SourceSchedulerCountReplies.answers(emit _ event events)=
 replies event++SourceSchedulerCountReplies.answers events.
Proof. destruct event as[ev|];[destruct ev|];reflexivity. Qed.
End SourceSchedulerReplySteps.
Print Assumptions SourceSchedulerReplySteps.projection.
Print Assumptions SourceSchedulerReplySteps.receipt_supported.
