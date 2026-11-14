(** The actual deferred reads have finite support in the base's own keys.
    These lemmas justify materializing precisely the worker's fixed view. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceDeferredBase SourceDeferredView.
Import ListNotations SourceDeferredBase.
Unset Implicit Arguments.
Module SourceDeferredSupport.
Definition keys(B:BaseIdx):=concat(map(fun m=>map fst m)B).
Lemma get_key m n v:get m n=Some v->In n(map fst m).
Proof.
 induction m as[|[k x]m IH];intro Found;[discriminate|].
 cbn[get]in Found;cbn[map fst];destruct(Name_eqb k n)eqn:Same.
 - apply Name_eqb_eq in Same;left;exact Same.
 - right;apply IH;exact Found.
Qed.
Theorem base_key hash B n v:baseGet hash B n=Some v->In n(keys B).
Proof.
 unfold baseGet;destruct(nth_error B(shard hash n(length B)))as[m|]eqn:Shard;intro Found;[|discriminate].
 apply in_concat;exists(map fst m);split.
 - apply in_map; eapply nth_error_In;exact Shard.
 - apply(get_key m n v);exact Found.
Qed.
Definition indexed hash B slots v n:option(nat*ConstantInfo):=
 match baseGet hash B n with None=>None|Some(c,(k,j))=>
 if c<?v then option_map(fun ci=>(c,ci))(slotGet slots k j)else None end.
Theorem indexed_support hash B slots v n x:indexed hash B slots v n=Some x->In n(keys B).
Proof.
 unfold indexed;destruct(baseGet hash B n)as[[c[k j]]|]eqn:Found;[|discriminate].
 intro;exact(base_key hash B n(c,(k,j))Found).
Qed.
Theorem indexed_below hash B slots v n c ci:indexed hash B slots v n=Some(c,ci)->c<v.
Proof.
 unfold indexed;destruct(baseGet hash B n)as[[d[k j]]|];[|discriminate].
 destruct(d<?v)eqn:Inside;[|discriminate];destruct(slotGet slots k j)as[x|];[|discriminate].
 cbn[option_map];intro Same;injection Same;intros;subst d;apply Nat.ltb_lt;exact Inside.
Qed.
Theorem indexed_find hash B slots v n:
 option_map snd(indexed hash B slots v n)=find hash B slots v n.
Proof.
 unfold indexed,find;destruct(baseGet hash B n)as[[c[k j]]|];[|reflexivity].
 destruct(c<?v);[destruct(slotGet slots k j)|];reflexivity.
Qed.
Theorem table_support hash B slots v n t:findTable hash B slots v n=Some t->In n(keys B).
Proof.
 unfold findTable;destruct(baseGet hash B n)as[[c[k j]]|]eqn:Found;[|discriminate].
 intro;exact(base_key hash B n(c,(k,j))Found).
Qed.
Theorem table_name hash B slots v n t:findTable hash B slots v n=Some t->pt_structName t=n.
Proof.
 unfold findTable;destruct(baseGet hash B n)as[[c[k j]]|];[|discriminate].
 destruct(c<?v);[|discriminate];destruct(slotTables slots k)as[ts|];[|discriminate].
 intro Found;exact(proj2(SourceDeferredView.last_found n ts t Found)).
Qed.
End SourceDeferredSupport.
Print Assumptions SourceDeferredSupport.indexed_below.
Print Assumptions SourceDeferredSupport.table_name.
