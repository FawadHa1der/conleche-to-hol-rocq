(** Cache hits retain a concrete, already-derived root frame for their
    exact name, universe arguments and parameter expressions. A hit is
    never treated as an unproved property of an abstract container. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity
  CtorCheckFacts FormerReplacementReading NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCacheFacts.
Import BlockInstallation BlockPositivity.
Module NP:=NestedPositivity.
Lemma key_equal:forall a b,keyEq a b=true->a=b.
Proof.
  intros[n us ds][n' us' ds']equal;unfold keyEq in equal;cbn[keyName keyLevels keyArgs]in equal.
  apply andb_true_iff in equal as[equal args];apply andb_true_iff in equal as[names levels].
  apply Name_eqb_eq in names;apply FormerReplacementReading.levelListEq_sound in levels;
    apply ConstructorCheckFacts.exprListEq_sound in args;subst;reflexivity.
Qed.
Lemma hit:forall key keys,existsb(keyEq key)keys=true->In key keys.
Proof.
  intros key keys found;apply existsb_exists in found as[other[member equal]];
    apply key_equal in equal;subst other;exact member.
Qed.
Theorem accepted_keys:forall grp us ds keys key,
  In key(nestAcceptGroup us ds grp keys)->
  In key keys \/exists name ty,In(name,ty)grp /\key=mkNestKey name us ds.
Proof.
  induction grp as[|[name ty]grp ih];intros us ds keys key member;[left;exact member|].
  cbn[nestAcceptGroup]in member.
  destruct(existsb(keyEq(mkNestKey name us ds))keys)eqn:present.
  - destruct(ih us ds keys key member)as[old|[n[t[location equal]]]];
      [left;exact old|right;exists n,t;split;[right;exact location|exact equal]].
  - destruct(ih us ds(keys++[mkNestKey name us ds])key member)as[old|[n[t[location equal]]]].
    + apply in_app_iff in old as[old|[equal|impossible]];
        [left;exact old|right;exists name,ty;split;[left;reflexivity|symmetry;exact equal]|contradiction].
    + right;exists n,t;split;[right;exact location|exact equal].
Qed.
Section Recorded.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition FrameFor key:Prop:=exists grp trees,
  In(keyName key)(map fst grp) /\NP.PosD ops env ctx(NP.frame[](keyLevels key)(keyArgs key)grp)trees.
Definition Keys keys:=forall key,In key keys->FrameFor key.
Definition State(st:NestState):=Keys(stateKeys st).
Lemma empty:State emptyState.
Proof. intros key impossible;contradiction. Qed.
Theorem cached:forall st key,State st->existsb(keyEq key)(stateKeys st)=true->FrameFor key.
Proof. intros st key old found;exact(old key(hit key(stateKeys st)found)). Qed.
Theorem accept:forall grp us ds trees keys,
  NP.PosD ops env ctx(NP.frame[]us ds grp)trees->Keys keys->Keys(nestAcceptGroup us ds grp keys).
Proof.
  intros grp us ds trees keys frame prior key member.
  destruct(accepted_keys grp us ds keys key member)as[old|[name[ty[location ->]]]];[exact(prior key old)|].
  exists grp,trees;split;[change(In name(map fst grp));apply in_map with(f:=@fst Name Expr)in location;exact location|exact frame].
Qed.
End Recorded.
End NestedCacheFacts.
Print Assumptions NestedCacheFacts.accept.
