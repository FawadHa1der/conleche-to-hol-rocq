(** Total callbacks at the scheduler's checked TreeSet boundary. The
    fallback branches extend functions to malformed trees only; the
    checked representation invariant proves those branches unreachable. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeOrder SourceTreeSet SourceTreeInsert SourceTreeErase.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredTreeValues.
Module T:=SourceTreeSet.
Module I:=SourceTreeInsert.
Module E:=SourceTreeErase.
Definition insert key t:=match I.insertIfNew key t with Some out=>out|None=>t end.
Definition erase key t:=match E.run key t with Some out=>out|None=>t end.
Definition pop t:=match minimum t with None=>(None,t)|Some key=>(Some key,erase key t)end.
Theorem inserted key t:T.WellFormed t->T.WellFormed(insert key t) /\
 (forall x,In x(keys(insert key t))<->x=key \/ In x(keys t)) /\
 size(insert key t)=if contains key t then size t else S(size t).
Proof.
 intro Good;destruct(T.inserted t key Good)as[out[Run[Valid[Members Size]]]].
 unfold insert;rewrite Run;split;[exact Valid|split;assumption].
Qed.
Theorem erased key t:T.WellFormed t->T.WellFormed(erase key t) /\
 (forall x,In x(keys(erase key t))<->x<>key /\ In x(keys t)) /\
 size(erase key t)=if contains key t then size t-1 else size t.
Proof.
 intro Good;destruct(T.erased t key Good)as[out[Run[Valid[Members Size]]]].
 unfold erase;rewrite Run;split;[exact Valid|split;assumption].
Qed.
Lemma minimum_none t:minimum t=None<->t=Leaf.
Proof.
 rewrite minimum_head;split.
 - intro Empty;apply keys_empty;destruct(keys t);[reflexivity|discriminate].
 - intro Empty;subst t;reflexivity.
Qed.
Theorem popped t:T.WellFormed t->T.WellFormed(snd(pop t)) /\
 match fst(pop t)with
 |None=>t=Leaf /\ snd(pop t)=t
 |Some key=>In key(keys t) /\ (forall x,In x(keys t)->key<=x) /\
   (forall x,In x(keys(snd(pop t)))<->x<>key /\ In x(keys t)) /\ S(size(snd(pop t)))=size t end.
Proof.
 intros[Balance Order];unfold pop;destruct(minimum t)as[key|]eqn:Min;cbn[fst snd].
 - destruct(erased key t ltac:(split;assumption))as[Good[Members Size]].
   destruct(SourceTreeOrder.minimum_least t key Order Min)as[Present Least].
   pose proof(contains_complete t Order key Present)as Found;rewrite Found in Size.
   assert(Positive:0<size t).
   {rewrite(size_exact t Balance);destruct(keys t);[contradiction|cbn[length];lia]. }
   split;[exact Good|split;[exact Present|split;[exact Least|split;[exact Members|lia]]]].
 - split;[split;assumption|split;[apply minimum_none;exact Min|reflexivity]].
Qed.
Theorem positive_pop t:T.WellFormed t->0<size t->exists key,
 fst(pop t)=Some key /\ T.WellFormed(snd(pop t)) /\
 S(size(snd(pop t)))=size t /\ In key(keys t) /\ (forall x,In x(keys t)->key<=x) /\
 (forall x,In x(keys(snd(pop t)))<->x<>key /\ In x(keys t)).
Proof.
 intros Good Positive;destruct(popped t Good)as[Valid Outcome].
 destruct(fst(pop t))as[key|]eqn:Reply.
 - destruct Outcome as[Present[Least[Members Size]]];exists key;split;[reflexivity|split;[exact Valid|split;[exact Size|split;[exact Present|split;assumption]]]].
 - destruct Outcome as[Empty _];subst t;cbn[size]in Positive;lia.
Qed.
End SourceDeferredTreeValues.
Print Assumptions SourceDeferredTreeValues.positive_pop.
