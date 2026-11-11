(** Closed telescope fields depend only on the finite prefix of their
    valuation. This permits the stored presentation to use any base frame. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockPositivity OpenTyping SourceFrame HoleMono HoleFrame TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module BoundedTelescopeFrames.
Fixpoint Bounded k fs:Prop:=match fs with
  | []=>True
  | f::fs=>looseBVarsBounded k f=true /\Bounded(S k)fs end.
Lemma pis:forall fs tail k,looseBVarsBounded k(InductiveBlocks.mkPis fs tail)=true->
  Bounded k fs /\looseBVarsBounded(k+length fs)tail=true.
Proof.
  induction fs;intros tail k hb;cbn[InductiveBlocks.mkPis looseBVarsBounded]in hb.
  - split;[exact I|rewrite Nat.add_0_r;exact hb].
  - apply andb_true_iff in hb as[ha hb];destruct(IHfs tail(S k)hb)as[hfs ht].
    split;[exact(conj ha hfs)|replace(k+length(a::fs))with(S k+length fs)by(cbn;lia);exact ht].
Qed.
Lemma close_bound:forall e d k,BlockPositivity.bvarBound e<=k->BlockPositivity.fvarRange e<=d->
  BlockPositivity.bvarBound(closeN d k e)<=k+d.
Proof.
  induction e;intros d k hb hf;cbn[closeN BlockPositivity.bvarBound BlockPositivity.fvarRange]in *;try lia.
  - specialize(IHe1 d k);specialize(IHe2 d k);lia.
  - specialize(IHe1 d k);specialize(IHe2 d(S k));lia.
  - specialize(IHe1 d k);specialize(IHe2 d(S k));lia.
  - specialize(IHe1 d k);specialize(IHe2 d k);specialize(IHe3 d(S k));lia.
  - apply IHe;assumption.
Qed.
Section Frames.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition Agree k(rho rho':nat->V):=forall i,i<k->rho i=rho' i.
Lemma push_agree:forall k rho rho',Agree k rho rho'->forall x,Agree(S k)(push x rho)(push x rho').
Proof. intros k rho rho' he x[|i]hi;cbn;[reflexivity|apply he;lia]. Qed.
Lemma cons_agree:forall xs k rho rho',Agree k rho rho'->
  Agree(k+length xs)(HoleMonotonicity.consList xs rho)(HoleMonotonicity.consList xs rho').
Proof.
  induction xs;intros k rho rho' he;[rewrite Nat.add_0_r;exact he|].
  cbn[HoleMonotonicity.consList length];replace(k+S(length xs))with(S k+length xs)by lia.
  apply IHxs;apply push_agree;exact he.
Qed.
Theorem fitted:forall fs k,Bounded k fs->forall rho rho',Agree k rho rho'->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho fs xs<->HoleMonotonicity.SpineFit cval env phi rho' fs xs.
Proof.
  induction fs;intros k hb rho rho' he[|x xs];cbn[HoleMonotonicity.SpineFit];try tauto.
  destruct hb as[ha hb];rewrite(interp_bounded_ext cval env phi a k rho rho' ha he).
  rewrite(IHfs(S k)hb(push x rho)(push x rho')(push_agree k rho rho' he x)xs);reflexivity.
Qed.
Theorem hole:forall fs k,Bounded k fs->forall rho rho' g g',Agree k rho rho'->
  (forall xs,g xs=g' xs)->
  MemberHoleFrames.holeFam C M H cval env phi rho fs g=MemberHoleFrames.holeFam C M H cval env phi rho' fs g'.
Proof.
  induction fs;intros k hb rho rho' g g' he hg;[apply hg|].
  destruct hb as[ha hb];cbn[MemberHoleFrames.holeFam];rewrite(interp_bounded_ext cval env phi a k rho rho' ha he).
  apply lamV_congr;intros x hx;apply(IHfs(S k)hb);[apply push_agree;exact he|intro xs;apply hg].
Qed.
Theorem tower:forall fs k,Bounded k fs->forall rho rho' w,Agree k rho rho'->
  TupleTowers.towerSet C M w(TupleTowers.teleOfFields C M H cval env phi rho fs)=
  TupleTowers.towerSet C M w(TupleTowers.teleOfFields C M H cval env phi rho' fs).
Proof.
  intros fs k hb rho rho' w he;apply(P.ext H);intro z;rewrite !(TupleTowers.towerSet_members C M H).
  split;intros[xs[hfit hz]];exists xs;split;try exact hz;apply TupleTowers.fitsS_fields.
  - apply(proj1(fitted fs k hb rho rho' he xs));apply TupleTowers.fitsS_fields;exact hfit.
  - apply(proj2(fitted fs k hb rho rho' he xs));apply TupleTowers.fitsS_fields;exact hfit.
Qed.
End Frames.
End BoundedTelescopeFrames.
Print Assumptions BoundedTelescopeFrames.tower.
