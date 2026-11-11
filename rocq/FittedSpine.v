(** Recover the actual ordered spine from satisfaction at its own frame,
    and recover a fitting telescope from a graded application. No
    functional extensionality is needed for either reconstruction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts HoleMono
  SpineModel SatisfiedSpine CtorReturn BlockParameterValues.
Import ListNotations.
Unset Implicit Arguments.
Module FittedSpine.
Module HM:=HoleMonotonicity.
Module B:=InductiveBlocks.
Section Fitting.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma frame:forall fs rho rho' xs,(forall i,rho i=rho' i)->
  HM.SpineFit cval env phi rho fs xs->HM.SpineFit cval env phi rho' fs xs.
Proof.
  induction fs;intros rho rho'[|x xs]he hf;cbn[HM.SpineFit]in *;try contradiction;[exact I|].
  destruct hf as[hx ht];split.
  - rewrite <-(interp_ext cval env phi a he);exact hx.
  - apply(IHfs(push x rho)(push x rho')xs);[intros[|i];[reflexivity|apply he]|exact ht].
Qed.
Theorem fixed:forall fs xs rho,length xs=length fs->
  Sat cval env phi(rev fs)(HM.consList xs rho)->HM.SpineFit cval env phi rho fs xs.
Proof.
  intros fs xs rho hl hs;destruct(SatisfiedSpine.telescope cval env phi fs _ hs)as[ys[base[hfit[hy he]]]].
  assert(hxy:ys=xs).
  { apply nth_ext with(d:=pt)(d':=pt);[lia|intros i hi].
    rewrite <-(BlockParameterValues.consList_nth V ys base pt i hi).
    rewrite he;replace(length ys-1-i)with(length xs-1-i)by lia.
    apply BlockParameterValues.consList_nth;lia. }
  subst ys;apply(frame fs base rho xs);[|exact hfit].
  intro i;specialize(he(i+length xs)).
  rewrite !ConstructorReturnReading.consList_high in he by lia.
  replace(i+length xs-length xs)with i in he by lia;exact he.
Qed.
Theorem append_inv:forall fs gs xs ys rho,length xs=length fs->
  HM.SpineFit cval env phi rho(fs++gs)(xs++ys)->
  HM.SpineFit cval env phi rho fs xs /\HM.SpineFit cval env phi(HM.consList xs rho)gs ys.
Proof.
  induction fs;intros gs[|x xs]ys rho hl hf;cbn[length]in hl;try discriminate.
  - split;[exact I|exact hf].
  - cbn[List.app HM.SpineFit]in hf;destruct hf as[hx ht].
    destruct(IHfs gs xs ys(push x rho)ltac:(lia)ht)as[hs hgs];exact(conj(conj hx hs)hgs).
Qed.
Lemma arity:forall fs tail,SpineModel.teleArity(length fs)(B.mkPis fs tail)=true.
Proof. induction fs;intros;[reflexivity|apply IHfs]. Qed.
Lemma telefit:forall fs xs rho tail rest,length xs=length fs->
  SpineModel.TeleFit cval env phi rho(B.mkPis fs tail)xs rest->HM.SpineFit cval env phi rho fs xs.
Proof.
  induction fs;intros[|x xs]rho tail rest hl hf;try discriminate;[exact I|].
  cbn[length]in hl;cbn[B.mkPis]in hf;inversion hf;subst.
  split;[assumption|eapply IHfs;[lia|eassumption]].
Qed.
Theorem typed:forall fs xs rho tail f,length xs=length fs->SpineModel.Slots f xs->
  SpineModel.apps f xs<>pt->WellDenoted cval env phi rho(B.mkPis fs tail)->
  f ∈ˢ interp cval env phi rho(B.mkPis fs tail)->HM.SpineFit cval env phi rho fs xs.
Proof.
  intros fs xs rho tail f hl slots nonpoint wd member.
  destruct(@SpineModel.typed_spine_fits V ST cval env phi xs f rho(B.mkPis fs tail)slots nonpoint)
    as[rest[fit value]];[rewrite hl;apply arity|exact wd|exact member|].
  exact(telefit fs xs rho tail rest hl fit).
Qed.
End Fitting.
End FittedSpine.
Print Assumptions FittedSpine.fixed.
Print Assumptions FittedSpine.typed.
