(** Visited-set pruning introduces no constant references, and from an
    empty visited set it computes exactly the structural dependency set. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SyntaxEquality SourceUsedConstants SourceUsedConstantsReferences SourceUsedConstantsCoverage.
Import ListNotations SourceUsedConstants SourceUsedConstantsReferences.
Unset Implicit Arguments.
Module SourceUsedConstantsSoundness.
Theorem sound e:forall seen names name,
 In name(snd(go seen names e))->In name names\/In name(references e).
Proof.
 induction e as[i|i ty IH|level|value levels|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb c IHc|literal|value index child IH];
 intros seen names name;cbn[go];destruct(in_dec expr_eq_dec _ seen)as[Hit|Miss];cbn[fst snd];intro Member.
 all:try(left;exact Member).
 - exact(IH _ _ _ Member).
 - apply in_app_or in Member;exact Member.
 - destruct(go(EApp a b::seen)names a)as[seenA namesA]eqn:RunA.
   destruct(IHb seenA namesA name Member)as[Before|Child];[|right;apply in_or_app;right;exact Child].
   assert(First:In name(snd(go(EApp a b::seen)names a)))by(rewrite RunA;exact Before).
   destruct(IHa _ _ _ First)as[Original|Child];[left;exact Original|right;apply in_or_app;left;exact Child].
 - destruct(go(ELam a b::seen)names a)as[seenA namesA]eqn:RunA.
   destruct(IHb seenA namesA name Member)as[Before|Child];[|right;apply in_or_app;right;exact Child].
   assert(First:In name(snd(go(ELam a b::seen)names a)))by(rewrite RunA;exact Before).
   destruct(IHa _ _ _ First)as[Original|Child];[left;exact Original|right;apply in_or_app;left;exact Child].
 - destruct(go(EForall a b::seen)names a)as[seenA namesA]eqn:RunA.
   destruct(IHb seenA namesA name Member)as[Before|Child];[|right;apply in_or_app;right;exact Child].
   assert(First:In name(snd(go(EForall a b::seen)names a)))by(rewrite RunA;exact Before).
   destruct(IHa _ _ _ First)as[Original|Child];[left;exact Original|right;apply in_or_app;left;exact Child].
 - destruct(go(ELet a b c::seen)names a)as[seenA namesA]eqn:RunA.
   destruct(go seenA namesA b)as[seenB namesB]eqn:RunB.
   destruct(IHc seenB namesB name Member)as[BeforeB|ChildC];[|right;apply in_or_app;right;apply in_or_app;right;exact ChildC].
   assert(Second:In name(snd(go seenA namesA b)))by(rewrite RunB;exact BeforeB).
   destruct(IHb _ _ _ Second)as[BeforeA|ChildB];[|right;apply in_or_app;right;apply in_or_app;left;exact ChildB].
   assert(First:In name(snd(go(ELet a b c::seen)names a)))by(rewrite RunA;exact BeforeA).
   destruct(IHa _ _ _ First)as[Original|ChildA];[left;exact Original|right;apply in_or_app;left;exact ChildA].
 - destruct(IH(EProj value index child::seen)(names++[value])name Member)as[Before|Child].
   + apply in_app_or in Before;destruct Before as[Original|Added];[left;exact Original|right;destruct Added as[Same|Impossible];[left;exact Same|contradiction]].
   + right;right;exact Child.
Qed.
Theorem exact_membership e name:In name(snd(go[][]e))<->In name(references e).
Proof.
 split;[intro Member;destruct(sound e[][]name Member)as[Impossible|Reference];[contradiction|exact Reference]|].
 exact(SourceUsedConstantsCoverage.from_empty e name).
Qed.
End SourceUsedConstantsSoundness.
Print Assumptions SourceUsedConstantsSoundness.exact_membership.
