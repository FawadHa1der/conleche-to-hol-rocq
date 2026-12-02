(** Physical dispatch agrees with source-name dispatch when each compared
    pin has its checked name meaning. No injectivity premise is introduced. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLNatDepsDispatch.
Import ListNotations X64Words AguaL AguaLNatDepsDispatch.
Unset Implicit Arguments.
Module AguaLNatDepsChoice.
Fixpoint byName(names:nat->Syntax.Name)(query:Syntax.Name)(arms:list(nat*list nat)):=
 match arms with
 |[]=>None
 |(index,indices)::rest=>if Syntax.Name_eqb query(names index)then Some indices else byName names query rest
 end.
Theorem agrees s arms names query:
 (forall index indices,In(index,indices)arms->
  eqb(locals s 0)(locals s index)=Syntax.Name_eqb query(names index))->
 choose s arms=byName names query arms.
Proof.
 induction arms as[|[index indices]rest IH];intro Compared;[reflexivity|].
 cbn[choose byName];rewrite(Compared index indices(or_introl eq_refl)).
 destruct(Syntax.Name_eqb query(names index));[reflexivity|].
 apply IH;intros key values Member;exact(Compared key values(or_intror Member)).
Qed.
Theorem selected names query arms indices:
 byName names query arms=Some indices->exists key,In(key,indices)arms.
Proof.
 induction arms as[|[key values]rest IH];intro Found;[discriminate|].
 cbn[byName]in Found;destruct(Syntax.Name_eqb query(names key)).
 - injection Found as Same;subst indices;exists key;left;reflexivity.
 - destruct(IH Found)as[index Member];exists index;right;exact Member.
Qed.
End AguaLNatDepsChoice.
Print Assumptions AguaLNatDepsChoice.agrees.
