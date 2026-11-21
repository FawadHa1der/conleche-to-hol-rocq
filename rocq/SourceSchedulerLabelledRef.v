(** Ghost labels for actual overlapping get/decrement calls. Issuing a
    label adds no freshness check to the reference operation. A label is
    retired only at the actual modify release, not at invocation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory
 SourceSchedulerCountCalls SourceSchedulerCountHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerLabelledRef.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceSchedulerCountCalls.
Module R:=SourceSchedulerCountHistory.
Definition replace(labels:nat->option nat)owner token:=fun j=>if j=?owner then token else labels j.
Lemma same labels owner token:replace labels owner token owner=token.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other labels owner token j:j<>owner->replace labels owner token j=labels j.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Record State:=mkState{reference:C.Ref;pending:nat->option nat;issued:list nat;retired:list nat}.
Definition initial count:=mkState(P.initial count)(fun _=>None)[][] .
Definition request(token:option nat):H.Request nat nat:=match token with
 |None=>H.Get|Some _=>H.ModifyGet C.decrement end.
Definition called s raw owner token:=mkState raw(replace(pending s)owner token)
 (match token with Some label=>label::issued s|None=>issued s end)(retired s).
Definition released s raw owner:=mkState raw(replace(pending s)owner None)(issued s)
 (match pending s owner with Some label=>label::retired s|None=>retired s end).
Definition unchanged s raw:=mkState raw(pending s)(issued s)(retired s).
Definition invoke owner token s:=match H.invoke nat nat owner(request token)(reference s)with
 |None=>None|Some raw=>Some(called s raw owner token)end.
Definition advance owner s:=match P.tick owner(reference s)with
 |None=>None|Some(raw,event)=>Some((match event with
   |P.Modify who _ _ _=>released s raw who|_=>unchanged s raw end),event)end.
Inductive Step:State->P.Event nat nat->State->Prop:=
 |call:forall s owner token out,invoke owner token s=Some out->Step s P.Silent out
 |tick:forall s owner event out,advance owner s=Some(out,event)->Step s event out.
Inductive Runs:State->list(P.Event nat nat)->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem step_projection s event out:Step s event out->R.Step(reference s)event(reference out).
Proof.
 intro Run;destruct Run as[s owner token out Call|s owner event out Tick].
 - unfold invoke in Call;destruct(H.invoke nat nat owner(request token)(reference s))as[raw|]eqn:Actual;[|discriminate].
   injection Call as Equal;subst out;cbn[called reference];eapply R.call with(op:=request token);[destruct token;reflexivity||exact I|exact Actual].
 - unfold advance in Tick;destruct(P.tick owner(reference s))as[[raw ev]|]eqn:Actual;[|discriminate].
   injection Tick as Equal Event;subst event out;destruct ev;cbn[released unchanged reference];eapply R.advance;exact Actual.
Qed.
Theorem projection s events out:Runs s events out->R.Runs(reference s)events(reference out).
Proof. intro Run;induction Run;[constructor|eapply R.more;[apply step_projection;exact H|exact IHRun]]. Qed.
Theorem issued_step s event out:Step s event out->incl(issued s)(issued out) /\ (NoDup(issued out)->NoDup(issued s)).
Proof.
 intro Run;destruct Run as[s owner token out Call|s owner event out Tick].
 - unfold invoke in Call;destruct(H.invoke nat nat owner(request token)(reference s))as[raw|];[|discriminate].
   injection Call as Equal;subst out;cbn[called issued];destruct token;split.
   + intros label Member;right;exact Member.
   + intro Unique;inversion Unique;assumption.
   + apply incl_refl.
   + exact(fun x=>x).
 - unfold advance in Tick;destruct(P.tick owner(reference s))as[[raw ev]|];[|discriminate].
   injection Tick as Equal Event;subst event out;destruct ev;cbn[released unchanged issued];split;apply incl_refl||exact(fun x=>x).
Qed.
Theorem issued_run s events out:Runs s events out->incl(issued s)(issued out) /\ (NoDup(issued out)->NoDup(issued s)).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];[split;apply incl_refl||exact(fun x=>x)|].
 destruct(issued_step s event mid First)as[One Before];destruct IH as[Tail After];split.
 - eapply incl_tran;[exact One|exact Tail].
 - intro Unique;apply Before,After;exact Unique.
Qed.
End SourceSchedulerLabelledRef.
Print Assumptions SourceSchedulerLabelledRef.projection.
