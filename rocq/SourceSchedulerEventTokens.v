(** Cursor and completed-publication events select precisely a record's
    distinct dependency tokens. The reverse dependency graph used by
    release is connected to the same selection, including earlierness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceInstallDependencyCounts SourceSchedulerDependencyTokens
 SourceDependencyGraph SourceDependencyEdgeAssembly.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerEventTokens.
Module D:=SourceInstallDependencyCounts.
Module T:=SourceSchedulerDependencyTokens.
Module G:=SourceDependencyGraph.
Module E:=SourceDependencyEdgeAssembly.
Inductive Event:=Cursor(key:nat)|Published(key:nat).
Section Program.
Variables(hash:Name->nat)(base:SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Declaration)(record:nat).
Definition token event:=match event with
 |Cursor key=>if key=?record then Some key else None
 |Published key=>if in_dec Nat.eq_dec key(D.dependencies hash base gate ds record)then Some key else None end.
Fixpoint labels events:=match events with[]=>[]|event::rest=>match token event with
 |Some key=>key::labels rest|None=>labels rest end end.
Theorem selected event key:token event=Some key->In key(T.initial hash base gate ds record).
Proof.
 unfold token,T.initial;destruct event as[value|value].
 - destruct(value=?record)eqn:Same;[|discriminate];intro Run;injection Run as Equal;subst value.
   apply Nat.eqb_eq in Same;subst key;left;reflexivity.
 - destruct(in_dec Nat.eq_dec value(D.dependencies hash base gate ds record))as[Member|Absent];[|discriminate].
   intro Run;injection Run as Equal;subst value;right;exact Member.
Qed.
Lemma cursor_key key value:token(Cursor key)=Some value->key=record /\ value=record.
Proof.
 unfold token;destruct(key=?record)eqn:Same;[|discriminate];intro Run;injection Run as Equal;apply Nat.eqb_eq in Same;split;congruence.
Qed.
Lemma published_key key value:token(Published key)=Some value->key=value /\ key<record.
Proof.
 unfold token;destruct(in_dec Nat.eq_dec key(D.dependencies hash base gate ds record))as[Member|Absent];[|discriminate].
 intro Run;injection Run as Equal;split;[exact Equal|].
 pose proof(D.earlier hash base gate ds record)as Earlier;rewrite Forall_forall in Earlier;apply Earlier;exact Member.
Qed.
Theorem injective first second key:token first=Some key->token second=Some key->first=second.
Proof.
 intros First Second;destruct first as[a|a];destruct second as[b|b].
 - apply cursor_key in First,Second;destruct First as[-> _];destruct Second as[-> _];reflexivity.
 - apply cursor_key in First;apply published_key in Second;destruct First,Second;lia.
 - apply published_key in First;apply cursor_key in Second;destruct First,Second;lia.
 - apply published_key in First,Second;destruct First as[-> _];destruct Second as[-> _];reflexivity.
Qed.
Theorem member events:forall key,In key(labels events)<->exists event,In event events /\ token event=Some key.
Proof.
 induction events as[|event rest IH];intro key;[cbn[labels In];split;[contradiction|intros[e[Impossible _]];contradiction]|].
 cbn[labels];destruct(token event)as[value|]eqn:Call.
 - cbn[In];rewrite IH;split.
   + intros[Equal|[e[Member Token]]];[subst value;exists event;split;[left;reflexivity|exact Call]|exists e;split;[right;exact Member|exact Token]].
   + intros[e[[Equal|Member]Token]];[subst e;rewrite Call in Token;injection Token as Equal;left;exact Equal|right;exists e;split;assumption].
 - rewrite IH;split.
   + intros[e[Member Token]];exists e;split;[right;exact Member|exact Token].
   + intros[e[[Equal|Member]Token]];[subst e;rewrite Call in Token;discriminate|exists e;split;assumption].
Qed.
Theorem distinct events:NoDup events->NoDup(labels events).
Proof.
 intro Unique;induction Unique as[|event rest Fresh Unique IH];[constructor|].
 cbn[labels];destruct(token event)as[key|]eqn:Call;[constructor;[|exact IH]|exact IH].
 intro Member;apply member in Member;destruct Member as[e[Present Token]].
 pose proof(injective event e key Call Token)as Equal;subst e;contradiction.
Qed.
Theorem included events:incl(labels events)(T.initial hash base gate ds record).
Proof. intros key Member;apply member in Member;destruct Member as[e[_ Call]];eapply selected;exact Call. Qed.
Theorem release key n:record<n->token(Published key)=Some key<->In record(E.dependents hash base gate ds n key).
Proof.
 intro Inside;rewrite G.reverse;unfold token;destruct(in_dec Nat.eq_dec key(D.dependencies hash base gate ds record));intuition congruence.
Qed.
End Program.
End SourceSchedulerEventTokens.
Print Assumptions SourceSchedulerEventTokens.distinct.
Print Assumptions SourceSchedulerEventTokens.release.
