(** Exact scheduler TreeSet interface. Cardinality laws are proved from
    unique ordered keys, not assumed from cached representation fields. *)
From Stdlib Require Import Lists.List Sorting.Sorted Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeOrder SourceTreeInsert
 SourceTreeInsertContents SourceTreeErase SourceTreeEraseContents.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeSet.
Module I:=SourceTreeInsert.
Module IC:=SourceTreeInsertContents.
Module E:=SourceTreeErase.
Module EC:=SourceTreeEraseContents.
Definition WellFormed t:=Balanced t /\ Ordered t.
Theorem empty:WellFormed Leaf.
Proof. split;constructor. Qed.
Lemma unique t:Ordered t->NoDup(keys t).
Proof.
 intro Order;pose proof(SourceTreeOrder.flattened t Order)as Sorted.
 induction Sorted as[|x rest Tail IH Lower];constructor;[|exact IH].
 intro Member;rewrite Forall_forall in Lower;pose proof(Lower x Member);lia.
Qed.
Theorem inserted t key:WellFormed t->exists out,I.insertIfNew key t=Some out /\
 WellFormed out /\ (forall x,In x(keys out)<->x=key \/ In x(keys t)) /\
 size out=if contains key t then size t else S(size t).
Proof.
 intros[Balance Order];destruct(I.set_complete t Balance key)as[out[Run[Good[Low High]]]].
 destruct(IC.set_contents t key out Balance Order Run)as[Ordered Members].
 exists out;split;[exact Run|split;[split;assumption|split;[exact Members|]]].
 unfold I.insertIfNew in Run;destruct(contains key t)eqn:Found.
 - injection Run as Equal;subst out;reflexivity.
 - assert(Fresh:~In key(keys t))by(intro Member;pose proof(contains_complete t Order key Member);congruence).
   assert(Unique:NoDup(key::keys t))by(constructor;[exact Fresh|apply unique;exact Order]).
   assert(Included:incl(key::keys t)(keys out)).
   {intros x[Equal|Old];apply Members;[left;symmetry;exact Equal|right;exact Old]. }
   pose proof(NoDup_incl_length Unique Included)as Length;cbn[length]in Length.
   rewrite<-(size_exact t Balance),<-(size_exact out Good)in Length;lia.
Qed.
Theorem erased t key:WellFormed t->exists out,E.run key t=Some out /\
 WellFormed out /\ (forall x,In x(keys out)<->x<>key /\ In x(keys t)) /\
 size out=if contains key t then size t-1 else size t.
Proof.
 intros[Balance Order];destruct(E.complete t Balance key)as[out[Run[Good[Low High]]]].
 destruct(EC.complete t Balance Order key out Run)as[Ordered Members].
 exists out;split;[exact Run|split;[split;assumption|split;[exact Members|]]].
 destruct(contains key t)eqn:Found.
 - assert(Present:In key(keys t))by(apply contains_sound;exact Found).
   assert(Fresh:~In key(keys out))by(intro Member;apply Members in Member;tauto).
   assert(Unique:NoDup(key::keys out))by(constructor;[exact Fresh|apply unique;exact Ordered]).
   assert(Included:incl(key::keys out)(keys t)).
   {intros x[Equal|Old];[subst x;exact Present|apply Members in Old;tauto]. }
   pose proof(NoDup_incl_length Unique Included)as Length;cbn[length]in Length.
   rewrite<-(size_exact t Balance),<-(size_exact out Good)in Length;lia.
 - assert(Fresh:~In key(keys t))by(intro Member;pose proof(contains_complete t Order key Member);congruence).
   assert(Included:incl(keys t)(keys out)).
   {intros x Old;apply Members;split;[intro Equal;subst x;contradiction|exact Old]. }
   pose proof(NoDup_incl_length(unique t Order)Included)as Length.
   rewrite<-(size_exact t Balance),<-(size_exact out Good)in Length;lia.
Qed.
End SourceTreeSet.
Print Assumptions SourceTreeSet.inserted.
Print Assumptions SourceTreeSet.erased.
