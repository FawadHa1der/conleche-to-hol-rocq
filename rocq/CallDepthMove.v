(** Relocate the class check's annotated field openers to the rule's
    prefix depth. Variables below the cut remain exactly unchanged.
    These are pure syntax equations, not a replay of checker callbacks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CallSubstitutionSyntax CanonicalHoleSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CallDepthMove.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Fixpoint move cut dst e:=match e with
  |EFVar i ty=>if i<?cut then EFVar i ty else EFVar(i-cut+dst)(move cut dst ty)
  |EApp f a=>EApp(move cut dst f)(move cut dst a)
  |ELam a t=>ELam(move cut dst a)(move cut dst t)
  |EForall a t=>EForall(move cut dst a)(move cut dst t)
  |ELet a v t=>ELet(move cut dst a)(move cut dst v)(move cut dst t)
  |EProj n i t=>EProj n i(move cut dst t)|_=>e end.
Lemma self:forall e cut dst,fvarRange e<=cut->move cut dst e=e.
Proof.
  induction e;intros cut dst bound;cbn[fvarRange]in bound;cbn[move];try reflexivity.
  - assert((n<?cut)=true)by(apply Nat.ltb_lt;lia);rewrite H;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by lia;reflexivity.
  - rewrite IHe by lia;reflexivity.
Qed.
Lemma instantiate:forall e cut dst v k,
  move cut dst(instantiate1 e v k)=instantiate1(move cut dst e)(move cut dst v)k.
Proof.
  induction e;intros;cbn[instantiate1 move];try congruence.
  - destruct(n=?k);[reflexivity|destruct(k<?n);reflexivity].
  - destruct(n<?cut);reflexivity.
Qed.
Lemma erasure:forall e cut dst,eraseFVarTys(move cut dst e)=move cut dst(eraseFVarTys e).
Proof.
  induction e;intros;unfold eraseFVarTys in *;cbn[replaceFVars move];try congruence;destruct(n<?cut);reflexivity.
Qed.
Lemma erased:forall a b,ErasedEq a b->forall cut dst,ErasedEq(move cut dst a)(move cut dst b).
Proof. intros a b equal cut dst;unfold ErasedEq in *;rewrite !erasure,equal;reflexivity. Qed.
Lemma bound:forall e cut dst,bvarBound(move cut dst e)=bvarBound e.
Proof. induction e;intros;cbn[move bvarBound];try congruence;destruct(n<?cut);reflexivity. Qed.
Lemma head:forall e cut dst,getAppFn(move cut dst e)=move cut dst(getAppFn e).
Proof. induction e;intros;cbn[move getAppFn];try congruence;destruct(n<?cut);reflexivity. Qed.
Lemma args:forall e cut dst,getAppArgs(move cut dst e)=map(move cut dst)(getAppArgs e).
Proof.
  induction e;intros;cbn[move getAppArgs];try reflexivity.
  - destruct(n<?cut);reflexivity.
  - rewrite IHe1,map_app;reflexivity.
Qed.
Lemma apps:forall xs e cut dst,move cut dst(mkAppN e xs)=mkAppN(move cut dst e)(map(move cut dst)xs).
Proof. induction xs;intros;[reflexivity|cbn[mkAppN map];apply IHxs]. Qed.
Lemma occurrence:forall e cut dst names,nestOcc names 0 0(move cut dst e)=nestOcc names 0 0 e.
Proof. induction e;intros;cbn[move nestOcc];try congruence;destruct(n<?cut);reflexivity. Qed.
Lemma strips:forall n e tele leaf,InductiveBlocks.stripPis n e=Some(tele,leaf)->forall cut dst,
  InductiveBlocks.stripPis n(move cut dst e)=Some(map(move cut dst)tele,move cut dst leaf).
Proof.
  induction n;intros e tele leaf run cut dst.
  - cbn[InductiveBlocks.stripPis]in run;inversion run;subst;reflexivity.
  - destruct e;try discriminate;cbn[InductiveBlocks.stripPis]in run.
    destruct(InductiveBlocks.stripPis n e2)as[[ds last]|]eqn:rest;try discriminate.
    inversion run;subst;cbn[move InductiveBlocks.stripPis];rewrite(IHn _ _ _ rest);reflexivity.
Qed.
Lemma domains:forall xs e ys,targetPiDomsWith xs e=Some ys->forall cut dst,
  targetPiDomsWith(map(move cut dst)xs)(move cut dst e)=Some(map(move cut dst)ys).
Proof.
  induction xs;intros e ys run cut dst.
  - inversion run;reflexivity.
  - destruct e;try discriminate;cbn[targetPiDomsWith]in run.
    destruct(targetPiDomsWith xs(instantiate1 e2 a 0))as[rest|]eqn:tail;try discriminate.
    inversion run;subst;cbn[map move targetPiDomsWith];rewrite <-instantiate,(IHxs _ _ tail);reflexivity.
Qed.
Theorem opened:forall n e depth vs leaf,openPisAtFvars n e depth=Some(vs,leaf)->forall cut dst,cut<=depth->
  openPisAtFvars n(move cut dst e)(depth-cut+dst)=Some(map(move cut dst)vs,move cut dst leaf).
Proof.
  induction n;intros e depth vs leaf run cut dst low.
  - inversion run;reflexivity.
  - destruct e;try discriminate;cbn[openPisAtFvars]in run.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar depth e1)0)(S depth))as[[ws last]|]eqn:tail;try discriminate.
    inversion run;subst;cbn[move openPisAtFvars map].
    pose proof(IHn _ _ _ _ tail cut dst ltac:(lia))as next.
    rewrite instantiate in next;cbn[move]in next;assert((depth<?cut)=false)by(apply Nat.ltb_ge;exact low);rewrite H in next.
    replace(S depth-cut+dst)with(S(depth-cut+dst))in next by lia;rewrite next,H;reflexivity.
Qed.
End CallDepthMove.
Print Assumptions CallDepthMove.opened.
