(** Whole-state preservation for exact level comparison and capped bulk
    substitution. Mode-dependent memo backing remains unchanged. *)
From ConLeche Require Import Syntax LevelCompare BlockInstall CachedMap CachedState CachedStored
  CachedLevels CachedBulk CachedInvariant.
Unset Implicit Arguments.
Module CachedSyntaxEffects.
Import BlockInstallation CachedState CachedInvariant.
Local Opaque UniverseCompare.defaultFuel CachedBulk.instCCapC.
Theorem equivalence:forall mode env s l r b out,CSOK mode env s ->
  CachedLevels.isEquivLM l r s=ret(b,out) ->CSOK mode env out /\b=UniverseCompare.isEquiv l r.
Proof.
  intros mode env s l r b out hs hr.
  destruct(CachedLevels.preserves l r s b out(levels _ _ _ hs)hr)as[hb hp];split;[|exact hb].
  unfold CachedLevels.isEquivLM in hr;destruct(Level_eqb l r);[inversion hr;subst;exact hs|].
  destruct(CachedMap.get levelPairDec(eqvC s)(l,r));[inversion hr;subst;exact hs|].
  destruct(CachedLevels.simplifyMemo(lsimpC s)l)as[ls sm].
  destruct(CachedLevels.simplifyMemo sm r)as[rs sm'];inversion hr;subst;constructor.
  - destruct(stored _ _ _ hs);constructor;assumption.
  - exact hp.
  - exact(nonzero _ _ _ hs).
  - exact(instantiation _ _ _ hs).
  - exact(plain _ _ _ hs).
  - exact(eager _ _ _ hs).
Qed.
Theorem bulk:forall mode env s e vs d v out,CSOK mode env s ->
  CachedBulk.instListM e vs d s=ret(v,out) ->CSOK mode env out /\v=ListInstantiation.ListInstantiation.instantiateList e vs d.
Proof.
  intros mode env s e vs d v out hs hr.
  destruct(CachedBulk.instList_correct e vs d s(instantiation _ _ _ hs))as[t[ht hi]].
  rewrite hr in ht;inversion ht;subst t v;split;[|reflexivity].
  unfold CachedBulk.instListM in hr;destruct(Nat.leb(BlockPositivity.BlockPositivity.bvarBound e)d);
    [inversion hr;subst;exact hs|].
  destruct(CachedMap.get instKeyDec(instC s)(e,vs,d));[inversion hr;subst;exact hs|].
  inversion hr;subst;constructor.
  - destruct(stored _ _ _ hs);constructor;assumption.
  - destruct(levels _ _ _ hs);constructor;assumption.
  - exact(nonzero _ _ _ hs).
  - exact hi.
  - exact(plain _ _ _ hs).
  - exact(eager _ _ _ hs).
Qed.
Theorem equivalence_list:forall ls rs mode env s b out,CSOK mode env s ->
  CachedLevels.isEquivListLM ls rs s=ret(b,out) ->CSOK mode env out /\b=UniverseCompare.isEquivList ls rs.
Proof.
  induction ls as[|l ls ih];intros[|r rs]mode env s b out hs hr;
    try(inversion hr;subst;split;[exact hs|reflexivity]).
  cbn[CachedLevels.isEquivListLM]in hr;unfold bindC in hr.
  apply bind_ok in hr as[[answer post][he hr]];cbn[fst snd]in hr.
  destruct(equivalence mode env s l r answer post hs he)as[hp ha].
  cbn[UniverseCompare.isEquivList];rewrite <-ha.
  destruct answer as[[]|].
  - exact(ih rs mode env post b out hp hr).
  - inversion hr;subst;split;[exact hp|reflexivity].
  - inversion hr;subst;split;[exact hp|reflexivity].
Qed.
End CachedSyntaxEffects.
Print Assumptions CachedSyntaxEffects.bulk.
Print Assumptions CachedSyntaxEffects.equivalence_list.
