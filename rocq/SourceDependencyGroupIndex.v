(** The stored dependency-to-group positions are exactly the group
    array's indices after every actual append/update. No caller-supplied
    hash-map/index consistency witness is needed for constructed groups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import CachedMap SourceDependencyGroups.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGroupIndex.
Module G:=SourceDependencyGroups.
Theorem changed s d i k members:G.Indexed s->nth_error(G.groups s)i=Some(d,members)->
 G.Indexed(G.mkState(G.positions s)(G.change(G.groups s)i k)).
Proof.
 intros Valid Found key j;cbn[G.groups];change(G.index s key=Some j<->exists values,nth_error(G.change(G.groups s)i k)j=Some(key,values)).
 split.
 - intro Get;destruct(proj1(Valid key j)Get)as[values At].
   rewrite(G.change_lookup(G.groups s)i k d members Found j);destruct(j=?i)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst j;rewrite Found in At;injection At as Key Values;subst key values;exists(members++[k]);reflexivity.
   + exists values;exact At.
 - intros[values At];rewrite(G.change_lookup(G.groups s)i k d members Found j)in At.
   destruct(j=?i)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst j;injection At as Key Values;subst key values;apply(proj2(Valid d i));exists members;exact Found.
   + apply(proj2(Valid key j));exists values;exact At.
Qed.
Lemma new_index s d k key:
 G.index(G.mkState(CachedMap.put Nat.eq_dec(G.positions s)d(length(G.groups s)))(G.groups s++[(d,[k])]))key=
 if Nat.eq_dec key d then Some(length(G.groups s))else G.index s key.
Proof.
 unfold G.index;cbn[G.positions];destruct(Nat.eq_dec key d)as[->|Different].
 - apply CachedMap.get_put_same.
 - apply CachedMap.get_put_other;congruence.
Qed.
Theorem added s d k:G.Indexed s->G.index s d=None->
 G.Indexed(G.mkState(CachedMap.put Nat.eq_dec(G.positions s)d(length(G.groups s)))(G.groups s++[(d,[k])])).
Proof.
 intros Valid Missing key j;rewrite new_index;cbn[G.groups];split.
 - destruct(Nat.eq_dec key d)as[->|Different];intro Get.
   + injection Get as Equal;subst j;exists[k];rewrite G.push_lookup,Nat.ltb_irrefl,Nat.eqb_refl;reflexivity.
   + destruct(proj1(Valid key j)Get)as[values At];exists values.
     rewrite nth_error_app1;[exact At|apply nth_error_Some;rewrite At;discriminate].
 - intros[values At];rewrite G.push_lookup in At;destruct(j<?length(G.groups s))eqn:Before.
   + pose proof(proj2(Valid key j)(ex_intro _ values At))as Get.
     destruct(Nat.eq_dec key d)as[->|Different];[rewrite Missing in Get;discriminate|exact Get].
   + destruct(j=?length(G.groups s))eqn:Equal;[|discriminate].
     apply Nat.eqb_eq in Equal;subst j;injection At as Key Values;subst key values.
     destruct(Nat.eq_dec d d);[reflexivity|contradiction].
Qed.
Theorem step s d k:G.Indexed s->G.Indexed(G.add s d k).
Proof.
 intro Valid;unfold G.add;destruct(G.index s d)as[i|]eqn:Get.
 - destruct(proj1(Valid d i)Get)as[members At];apply(changed s d i k members Valid At).
 - apply added;assumption.
Qed.
Theorem fold deps k:forall s,G.Indexed s->G.Indexed(fold_left(fun s d=>G.add s d k)deps s).
Proof. induction deps;intros s Valid;[exact Valid|cbn[fold_left];apply IHdeps;apply step;exact Valid]. Qed.
End SourceDependencyGroupIndex.
Print Assumptions SourceDependencyGroupIndex.fold.
