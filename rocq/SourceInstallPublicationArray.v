(** Each interleaved array-reference step projects to its record's actual
    publication-control history. Other records are stuttering steps. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationHistory
 SourceInstallRecordState SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationArray.
Module S:=SourceInstallPublicationControl.
Module H:=SourceInstallPublicationHistory.
Module R:=SourceInstallRecordState.
Module P:=SourceTypedRefProtocol.
Module U:=ExportRoundsSet.
Section Payload.
Context(A:Type).
Definition Event:=(nat*P.Event(R.RecordState A)bool)%type.
Definition initial n:=repeat(S.initial A)n.
Fixpoint selected key(events:list Event):=match events with
 |[]=>[]|(index,event)::rest=>if index=?key then event::selected key rest else selected key rest end.
Inductive Step:list(S.State A)->Event->list(S.State A)->Prop:=
 |indexed:forall states key before event after,nth_error states key=Some before->S.Step A before event after->
 Step states(key,event)(U.set(S.State A)states key after).
Inductive Runs:list(S.State A)->list Event->list(S.State A)->Prop:=
 |done:forall states,Runs states[]states
 |more:forall states event mid events out,Step states event mid->Runs mid events out->Runs states(event::events)out.
Lemma same states key before after:nth_error states key=Some before->
 nth_error(U.set(S.State A)states key after)key=Some after.
Proof.
 intro At;rewrite U.lookup,Nat.eqb_refl.
 assert(Inside:(key<?length states)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Inside;reflexivity.
Qed.
Lemma other states index after key:key<>index->
 nth_error(U.set(S.State A)states index after)key=nth_error states key.
Proof. intro Different;rewrite U.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma size states key after:length(U.set(S.State A)states key after)=length states.
Proof. revert key;induction states;intros[|key];cbn[U.set];try reflexivity;cbn[length];rewrite IHstates;reflexivity. Qed.
Theorem length_preserved states events out:Runs states events out->length out=length states.
Proof.
 intro Run;induction Run;[reflexivity|rewrite IHRun;destruct H;apply size].
Qed.
Theorem projection states events out:Runs states events out->forall key before,nth_error states key=Some before->
 exists after,nth_error out key=Some after /\ S.Runs A before(selected key events)after.
Proof.
 intro Run;induction Run as[states|states event mid events out First Rest IH];intros key before At.
 - exists before;split;[exact At|constructor].
 - destruct First as[states index old event next Read One];cbn[selected];destruct(index=?key)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst index;rewrite At in Read;injection Read as Equal;subst old.
     destruct(IH key next(same states key before next At))as[after[Last Trace]].
     exists after;split;[exact Last|eapply S.more;[exact One|exact Trace]].
   + apply Nat.eqb_neq in Equal.
     assert(Mid:nth_error(U.set(S.State A)states index next)key=Some before)by(rewrite other by congruence;exact At).
     apply IH;exact Mid.
Qed.
Lemma initial_at n:forall key,key<n->nth_error(initial n)key=Some(S.initial A).
Proof.
 induction n as[|n IH];intros key Inside;[inversion Inside|].
 destruct key;cbn[initial repeat nth_error];[reflexivity|].
 apply IH;apply Nat.succ_lt_mono;exact Inside.
Qed.
Theorem record_once n events out:Runs(initial n)events out->forall key,key<n->H.publications A(selected key events)<=1.
Proof.
 intros Run key Inside;destruct(projection _ _ _ Run key(S.initial A)(initial_at n key Inside))as[after[At Trace]].
 apply(H.once A _ _ Trace).
Qed.
Theorem event_inside states events out:Runs states events out->forall key event,In(key,event)events->key<length states.
Proof.
 intro Run;induction Run as[states|states event mid events out First Rest IH];intros key ev Member;[contradiction|].
 destruct First as[states index old event next Read One];destruct Member as[Equal|Member].
 - injection Equal as Key Event;subst index;apply nth_error_Some;rewrite Read;discriminate.
 - pose proof(IH key ev Member)as Inside;rewrite size in Inside;exact Inside.
Qed.
End Payload.
End SourceInstallPublicationArray.
Print Assumptions SourceInstallPublicationArray.record_once.
