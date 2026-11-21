(** Each actual group insertion appends exactly one record to its own
    dependency's members and leaves every other group reading unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyGroups SourceDependencyGroupIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGroupRead.
Module G:=SourceDependencyGroups.
Module K:=SourceDependencyGroupIndex.
Definition read s d:=match G.index s d with
 |None=>[]|Some i=>match nth_error(G.groups s)i with None=>[]|Some(_,members)=>members end end.
Lemma found s d i members:G.index s d=Some i->nth_error(G.groups s)i=Some(d,members)->read s d=members.
Proof. intros Get At;unfold read;rewrite Get,At;reflexivity. Qed.
Lemma absent s d:G.index s d=None->read s d=[].
Proof. intro Get;unfold read;rewrite Get;reflexivity. Qed.
Lemma distinct_indices s d i key j:G.Indexed s->G.index s d=Some i->G.index s key=Some j->key<>d->j<>i.
Proof.
 intros Valid Get Other Different Equal;subst j.
 destruct(proj1(Valid d i)Get)as[members At];destruct(proj1(Valid key i)Other)as[values Found].
 rewrite At in Found;injection Found as Key Values;congruence.
Qed.
Theorem step s d k:G.Indexed s->forall key,
 read(G.add s d k)key=if key=?d then read s key++[k]else read s key.
Proof.
 intros Valid key;unfold G.add;destruct(G.index s d)as[i|]eqn:Get.
 - destruct(proj1(Valid d i)Get)as[members At].
   destruct(Nat.eq_dec key d)as[->|Different].
   + rewrite Nat.eqb_refl,(found s d i members Get At).
     apply(found _ d i(members++[k]));[exact Get|cbn[G.groups];rewrite(G.change_lookup(G.groups s)i k d members At i),Nat.eqb_refl;reflexivity].
   + assert(KD:(key=?d)=false)by(apply Nat.eqb_neq;exact Different);rewrite KD.
     destruct(G.index s key)as[j|]eqn:Other.
     * destruct(proj1(Valid key j)Other)as[values Found];rewrite(found s key j values Other Found).
       apply(found _ key j values);[exact Other|cbn[G.groups];rewrite(G.change_lookup(G.groups s)i k d members At j)].
       assert(JI:(j=?i)=false)by(apply Nat.eqb_neq;exact(distinct_indices s d i key j Valid Get Other Different));rewrite JI;exact Found.
     * rewrite(absent s key Other);apply absent;exact Other.
 - destruct(Nat.eq_dec key d)as[->|Different].
   + rewrite Nat.eqb_refl,(absent s d Get);cbn[app].
     apply(found _ d(length(G.groups s))[k]).
     * rewrite K.new_index;destruct(Nat.eq_dec d d);[reflexivity|contradiction].
     * cbn[G.groups];rewrite G.push_lookup,Nat.ltb_irrefl,Nat.eqb_refl;reflexivity.
   + assert(KD:(key=?d)=false)by(apply Nat.eqb_neq;exact Different);rewrite KD.
     destruct(G.index s key)as[j|]eqn:Other.
     * destruct(proj1(Valid key j)Other)as[values Found];rewrite(found s key j values Other Found).
       apply(found _ key j values).
       -- rewrite K.new_index;destruct(Nat.eq_dec key d);[contradiction|exact Other].
       -- cbn[G.groups];rewrite nth_error_app1;[exact Found|apply nth_error_Some;rewrite Found;discriminate].
     * rewrite(absent s key Other);apply absent;rewrite K.new_index;destruct(Nat.eq_dec key d);[contradiction|exact Other].
Qed.
End SourceDependencyGroupRead.
Print Assumptions SourceDependencyGroupRead.step.
