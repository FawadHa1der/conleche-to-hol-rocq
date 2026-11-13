(** A checked call matches its actual positivity node. Fresh and cached
    visits use their distinct ancestor/occurrence stacks; the node's
    checked key scope makes read-back independent of added frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeReadback SourceNodeMatch
  CallSubstitutionSyntax ClassMatchErasure RestoredTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallNodeMatch.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax RestoredTelescopeSyntax.
Lemma replace_below:forall e f g d,fvarRange e<=d->(forall i,i<d->f i=g i)->
  replaceFVars f e=replaceFVars g e.
Proof.
  induction e;intros f g d range same;cbn[fvarRange]in range;cbn[replaceFVars];try reflexivity.
  - rewrite same by lia;reflexivity.
  - rewrite(IHe1 f g d),(IHe2 f g d)by(assumption||lia);reflexivity.
  - rewrite(IHe1 f g d),(IHe2 f g d)by(assumption||lia);reflexivity.
  - rewrite(IHe1 f g d),(IHe2 f g d)by(assumption||lia);reflexivity.
  - rewrite(IHe1 f g d),(IHe2 f g d),(IHe3 f g d)by(assumption||lia);reflexivity.
  - rewrite(IHe f g d)by assumption;reflexivity.
Qed.
Theorem readback:forall ops env ctx t,SourceNodeRuns.Runs ops env ctx t->forall extra e,
  In e(keyArgs(SourcePosTree.key t))->
  replaceFVars(nestHoleImg ctx(extra++SourcePosTree.ancestor t))e=
    SourceNodeReadback.readback ctx(SourcePosTree.occurrence t)e.
Proof.
  intros ops env ctx t[deriv[member[stack scopes]]]extra e inside.
  pose proof(proj1(Forall_forall _ _)scopes e inside)as[closed[range scoped]].
  unfold SourceNodeReadback.readback;destruct stack as[same|empty].
  - rewrite same in *;apply(replace_below e _ _(hiAt ctx(length(SourcePosTree.occurrence t)))range).
    intros v bound;apply SourceNodeReadback.suffix;exact bound.
  - rewrite empty in *;rewrite app_nil_r;transitivity(replaceFVars(nestHoleImg ctx[])e).
    + apply(replace_below e _ _(hiAt ctx 0)range);intros v bound.
      pose proof(SourceNodeReadback.suffix ctx extra[]v bound)as eq;rewrite app_nil_r in eq;exact eq.
    + symmetry;apply(replace_below e _ _(hiAt ctx 0)range);intros v bound.
      pose proof(SourceNodeReadback.suffix ctx(SourcePosTree.occurrence t)[]v bound)as eq;rewrite app_nil_r in eq;exact eq.
Qed.
Lemma lower_cut:forall e low high D s,fvarRange e<=low->low<=high->
  substFvars low D s e=substFvars high D s e.
Proof.
  induction e;intros low high D s range order;cbn[fvarRange]in range;cbn[substFvars];try reflexivity.
  - assert((n<?low)=true)by(apply Nat.ltb_lt;lia);assert((n<?high)=true)by(apply Nat.ltb_lt;lia);rewrite H,H0;reflexivity.
  - rewrite(IHe1 low high),(IHe2 low high)by lia;reflexivity.
  - rewrite(IHe1 low high),(IHe2 low high)by lia;reflexivity.
  - rewrite(IHe1 low high),(IHe2 low high)by lia;reflexivity.
  - rewrite(IHe1 low high),(IHe2 low high),(IHe3 low high)by lia;reflexivity.
  - rewrite(IHe low high)by lia;reflexivity.
Qed.
Theorem call_readback:forall ops env ctx t,SourceNodeRuns.Runs ops env ctx t->forall extra prog b D fvs e,
  prog=extra++SourcePosTree.ancestor t->hiAt ctx(length prog)<=b->In e(keyArgs(SourcePosTree.key t))->
  ErasedEq(substFvars b D(callSubst ctx prog fvs)e)(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t)e).
Proof.
  intros ops env ctx t run extra prog b D fvs e stack depth inside.
  pose proof(proj1(Forall_forall _ _)(proj2(proj2(proj2 run)))e inside)as[closed[range scope]].
  assert(rangeProg:fvarRange e<=hiAt ctx(length prog)).
  { rewrite stack,length_app;unfold hiAt in *;lia. }
  pose proof(dom_substitution ctx prog fvs 0 D ltac:(lia)e ltac:(lia))as equal.
  cbn[firstn imagesAfter]in equal;rewrite Nat.add_0_r in equal.
  rewrite(lower_cut e(hiAt ctx(length prog))b D(callSubst ctx prog fvs)rangeProg depth)in equal.
  apply erased_sym;rewrite stack,(readback ops env ctx t run extra e inside)in equal;rewrite stack;exact equal.
Qed.
Lemma related:forall A B(R:A->B->Prop)xs ys,length xs=length ys->
  (forall j x y,nth_error xs j=Some x->nth_error ys j=Some y->R x y)->Forall2 R xs ys.
Proof.
  intros A B R xs;induction xs as[|x xs IH];intros[|y ys]size atIndex;try discriminate;[constructor|].
  constructor;[exact(atIndex 0 x y eq_refl eq_refl)|apply IH;[cbn[length]in size;lia|intros j a b;exact(atIndex(S j)a b)]].
Qed.
Theorem from_pre_at:forall walkOps walkEnv ops env p tys ctx t,SourceNodeRuns.Runs walkOps walkEnv ctx t->forall major us P stack extra,
  majorMember major=None->In(majorInd major)(map fst(SourcePosTree.group t))->us=keyLevels(SourcePosTree.key t)->
  targetClassMatch ops env p tys(majorOpeners major)(majorLevels major)(majorArgs major)us P=ret true->
  stack=extra++SourcePosTree.ancestor t->length P=length(keyArgs(SourcePosTree.key t))->
  (forall j a b,nth_error P j=Some a->
    nth_error(map(replaceFVars(nestHoleImg ctx stack))(keyArgs(SourcePosTree.key t)))j=Some b->ErasedEq a b)->
  SourceNodeMatch.Matches ops env p tys ctx major t.
Proof.
  intros walkOps walkEnv ops env p tys ctx t run major us P stack extra outside member levels matched frames size tied.
  split;[exact outside|split;[exact member|]].
  assert(equal:Forall2 ErasedEq P(map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t)))).
  { apply related;[rewrite length_map;exact size|intros j a b left right].
    rewrite nth_error_map in right;destruct(nth_error(keyArgs(SourcePosTree.key t))j)as[e|]eqn:item;try discriminate.
    inversion right;subst b;eapply erased_trans;[apply(tied j a(replaceFVars(nestHoleImg ctx stack)e)left);rewrite nth_error_map,item;reflexivity|].
    rewrite frames,(readback walkOps walkEnv ctx t run extra e(nth_error_In _ _ item));reflexivity. }
  rewrite <-(ClassMatchErasure.checked ops env p tys(majorOpeners major)(majorLevels major)(majorArgs major)
    (keyLevels(SourcePosTree.key t))P _ equal),<-levels;exact matched.
Qed.
Theorem from_call_at:forall walkOps walkEnv ops env p tys ctx t,SourceNodeRuns.Runs walkOps walkEnv ctx t->forall major us P args prog extra b D fvs,
  majorMember major=None->In(majorInd major)(map fst(SourcePosTree.group t))->us=keyLevels(SourcePosTree.key t)->
  targetClassMatch ops env p tys(majorOpeners major)(majorLevels major)(majorArgs major)us P=ret true->
  prog=extra++SourcePosTree.ancestor t->hiAt ctx(length prog)<=b->
  length P=length(keyArgs(SourcePosTree.key t))->firstn(length(keyArgs(SourcePosTree.key t)))args=keyArgs(SourcePosTree.key t)->
  (forall j a e,nth_error P j=Some a->nth_error args j=Some e->ErasedEq a(substFvars b D(callSubst ctx prog fvs)e))->
  SourceNodeMatch.Matches ops env p tys ctx major t.
Proof.
  intros walkOps walkEnv ops env p tys ctx t run major us P args prog extra b D fvs outside member levels matched stack depth size prefix tied.
  split;[exact outside|split;[exact member|]].
  assert(equal:Forall2 ErasedEq P(map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t)))).
  { apply related;[rewrite length_map;exact size|intros j a x left right].
    rewrite nth_error_map in right;destruct(nth_error(keyArgs(SourcePosTree.key t))j)as[e|]eqn:item;try discriminate.
    inversion right;subst x;assert(small:j<length(keyArgs(SourcePosTree.key t)))by(apply nth_error_Some;rewrite item;discriminate).
    assert(arg:nth_error args j=Some e).
    { pose proof(f_equal(fun xs=>nth_error xs j)prefix)as take;cbn beta in take;rewrite nth_error_firstn in take.
      assert((j<?length(keyArgs(SourcePosTree.key t)))=true)by(apply Nat.ltb_lt;exact small);rewrite H,item in take;exact take. }
    eapply erased_trans;[exact(tied j a e left arg)|exact(call_readback walkOps walkEnv ctx t run extra prog b D fvs e stack depth(nth_error_In _ _ item))]. }
  rewrite <-(ClassMatchErasure.checked ops env p tys(majorOpeners major)(majorLevels major)(majorArgs major)
    (keyLevels(SourcePosTree.key t))P _ equal),<-levels;exact matched.
Qed.
Definition from_pre (ops:CheckerOps)(env:Env):=from_pre_at ops env ops env.
Definition from_call (ops:CheckerOps)(env:Env):=from_call_at ops env ops env.
End SourceCallNodeMatch.
Print Assumptions SourceCallNodeMatch.from_pre.
Print Assumptions SourceCallNodeMatch.from_call.
