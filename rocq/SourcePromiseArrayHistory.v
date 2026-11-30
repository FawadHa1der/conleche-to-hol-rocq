(** Indexed executions of the actual promise protocol. A segment may
    contain a single invoke/tick or a completed resolver call; arbitrary
    interleavings are represented by choosing single-step segments.
    Every earlier resolved slot read remains true throughout the array. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseSlots SourcePromiseAtomic
 SourcePromiseReadHistory ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseArrayHistory.
Module P:=SourcePromiseProtocol.
Module S:=SourcePromiseSlots.
Module U:=ExportRoundsSet.
Section Payload.
Context(A:Type).
Inductive Step:list(P.State A)->list(P.State A)->Prop:=
 |indexed:forall states key before after,nth_error states key=Some before->P.Runs A before after->
 Step states(U.set(P.State A)states key after).
Inductive Runs:list(P.State A)->list(P.State A)->Prop:=
 |done:forall states,Runs states states
 |more:forall states mid out,Step states mid->Runs mid out->Runs states out.
Definition Good states:=Forall(P.Good A)states.
Definition Read default states key value:=exists state,nth_error states key=Some state /\ S.read A default state=Some value.
Lemma same states key before after:nth_error states key=Some before->
 nth_error(U.set(P.State A)states key after)key=Some after.
Proof.
 intro At;rewrite U.lookup,Nat.eqb_refl.
 assert(Inside:(key<?length states)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Inside;reflexivity.
Qed.
Lemma other states key after index:index<>key->nth_error(U.set(P.State A)states key after)index=nth_error states index.
Proof. intro Different;rewrite U.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem one states out:Step states out->Good states->Good out /\ length out=length states /\
 forall default key value,Read default states key value->Read default out key value.
Proof.
 intros Run All;destruct Run as[states index before after At Trace].
 assert(Valid:P.Good A before).
 { unfold Good in All;rewrite Forall_forall in All;apply All;eapply nth_error_In;exact At. }
 pose proof(proj1(P.first_wins A before after Trace Valid))as AfterGood.
 split.
 - unfold Good in *;revert index At;induction All;intros[|index]At;cbn[U.set];constructor;auto.
 - split;[apply U.size|].
   intros default key value[cell[Lookup ReadValue]];destruct(Nat.eq_dec key index)as[Equal|Different].
   + subst key;rewrite At in Lookup;injection Lookup as Equal;subst cell.
     exists after;split;[eapply same;exact At|eapply SourcePromiseReadHistory.retained;[exact Trace|exact Valid|exact ReadValue]].
   + exists cell;split;[rewrite other by exact Different;exact Lookup|exact ReadValue].
Qed.
Theorem history states out:Runs states out->Good states->Good out /\ length out=length states /\
 forall default key value,Read default states key value->Read default out key value.
Proof.
 intro Run;induction Run as[states|states mid out First Rest IH];intro GoodBefore.
 - split;[exact GoodBefore|split;[reflexivity|intros;assumption]].
 - destruct(one states mid First GoodBefore)as[Mid[Size Saved]].
   destruct(IH Mid)as[Final[Length Retained]];split;[exact Final|split;[congruence|]].
   intros default key value ReadValue;apply Retained,Saved;exact ReadValue.
Qed.
Theorem publish owner key value states out:S.publish A owner key value states=Some out->Runs states out.
Proof.
 unfold S.publish;destruct(nth_error states key)as[state|]eqn:At.
 - destruct(SourcePromiseAtomic.run A owner(Some value)state)as[next|]eqn:Call;[|discriminate].
   intro Result;injection Result as Equal;subst out;eapply more;[eapply indexed;[exact At|eapply SourcePromiseAtomic.history;exact Call]|constructor].
 - intro Result;injection Result as Equal;subst out;constructor.
Qed.
Theorem initial n:Good(repeat(P.initial A)n).
Proof. induction n;cbn[repeat];constructor;[apply P.initial_good|exact IHn]. Qed.
End Payload.
End SourcePromiseArrayHistory.
Print Assumptions SourcePromiseArrayHistory.history.
Print Assumptions SourcePromiseArrayHistory.publish.
