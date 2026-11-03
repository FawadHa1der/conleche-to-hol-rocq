(** Exact source instPisWith specializes the original de Bruijn telescope
    at the evaluated parameter values. The proof handles simultaneous
    parameters without assuming function extensionality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  BlockPositivity OpenSyntaxFacts OpenTyping HoleMono CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterTelescopeReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Module CR:=ConstructorReturnReading.
Lemma stripPis_bounds:forall n e bs tail, B.stripPis n e=Some(bs,tail)->
  forall d k,fvarRange e<=d->bvarBound e<=k->fvarRange tail<=d /\ bvarBound tail<=k+n.
Proof.
  induction n;intros e bs tail hs d k hf hb;cbn[B.stripPis]in hs.
  - inversion hs;subst;split;lia.
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[ads z]|]eqn:hz;try discriminate.
    inversion hs;subst;destruct(IHn e2 ads tail hz d(S k)ltac:(simpl in hf;lia)ltac:(simpl in hb;lia));split;lia.
Qed.
Lemma stripPis_instantiate1:forall n e bs tail,B.stripPis n e=Some(bs,tail)->
  forall a k,exists ads,B.stripPis n(instantiate1 e a k)=Some(ads,instantiate1 tail a(k+n)).
Proof.
  induction n;intros e bs tail hs a k;cbn[B.stripPis]in hs.
  - inversion hs;subst;exists[];rewrite Nat.add_0_r;reflexivity.
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[ads z]|]eqn:hz;try discriminate.
    inversion hs;subst;destruct(IHn e2 ads tail hz a(S k))as[gs hg].
    exists(instantiate1 e1 a k::gs);cbn[instantiate1 B.stripPis];rewrite hg;cbn[option_map fst snd];f_equal;f_equal;f_equal;lia.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma shiftE_consList:forall(xs:list V)rho i,shiftE(length xs)0(HM.consList xs rho)i=rho i.
Proof.
  intros xs rho i;unfold shiftE;assert(hi:(i <? 0)=false)by(apply Nat.ltb_ge;lia);rewrite hi,CR.consList_high by lia;f_equal;lia.
Qed.
Lemma instE_consList:forall(xs:list V)rho a i,
  instE a(length xs)(HM.consList xs rho)i=HM.consList xs(push a rho)i.
Proof.
  intros xs rho a i;unfold instE;destruct(i <? length xs)eqn:hi.
  - apply Nat.ltb_lt in hi;apply CR.consList_low;exact hi.
  - apply Nat.ltb_ge in hi;destruct(i =? length xs)eqn:he.
    + apply Nat.eqb_eq in he;subst i;rewrite CR.consList_high by lia;rewrite Nat.sub_diag;reflexivity.
    + apply Nat.eqb_neq in he;rewrite !CR.consList_high by lia;unfold push;destruct(i-length xs)eqn:hd;[lia|f_equal;lia].
Qed.
Lemma instantiate_under_spine:forall e a d(xs:list V)rho,
  fvarRange e<=d->bvarBound e<=S(length xs)->bvarBound a=0 ->
  interp cval env phi(HM.consList xs rho)(closeN d(length xs)(instantiate1 e a(length xs)))=
  interp cval env phi(HM.consList xs(push(interp cval env phi rho(readAt d a))rho))(closeN d(S(length xs))e).
Proof.
  intros e a d xs rho hf hb ha;rewrite(closeN_instantiate1 e a d(length xs)hf hb ha),interp_inst.
  assert(he:interp cval env phi(shiftE(length xs)0(HM.consList xs rho))(closeN d 0 a)=interp cval env phi rho(readAt d a)).
  { apply interp_ext;apply shiftE_consList. }
  rewrite he;apply interp_ext;apply instE_consList.
Qed.
Theorem instPisWith_read:forall args e result bs tail d,
  (forall a,In a args->fvarRange a<=d /\ bvarBound a=0)->
  fvarRange e<=d->bvarBound e=0->
  B.stripPis(length args)e=Some(bs,tail)->instPisWith args e=Some result ->forall rho,
  interp cval env phi rho(readAt d result)=
  interp cval env phi(HM.consList(map(fun a=>interp cval env phi rho(readAt d a))args)rho)
    (closeN d(length args)tail).
Proof.
  induction args as[|a args ih];intros e result bs tail d ha hf hb hs hr rho.
  - cbn[instPisWith]in hr;inversion hr;subst;cbn[B.stripPis]in hs;inversion hs;reflexivity.
  - destruct e;try discriminate;cbn[B.stripPis length]in hs.
    destruct(B.stripPis(length args)e2)as[[ads z]|]eqn:hz;try discriminate;inversion hs;subst bs z.
    destruct(stripPis_instantiate1(length args)e2 ads tail hz a 0)as[gs hg];cbn[Nat.add]in hg.
    rewrite(ih(instantiate1 e2 a 0)result gs(instantiate1 tail a(length args))d).
    + cbn[map HM.consList length];rewrite <-length_map with(f:=fun a=>interp cval env phi rho(readAt d a))(l:=args).
      apply instantiate_under_spine.
      * exact(proj1(stripPis_bounds(length args)e2 ads tail hz d 1 ltac:(simpl in hf;lia)ltac:(simpl in hb;lia))).
      * rewrite length_map;pose proof(proj2(stripPis_bounds(length args)e2 ads tail hz d 1 ltac:(simpl in hf;lia)ltac:(simpl in hb;lia)));lia.
      * exact(proj2(ha a(or_introl eq_refl))).
    + intros x hx;apply ha;right;exact hx.
    + apply fvarRange_instantiate1_bound;[simpl in hf;lia|exact(proj1(ha a(or_introl eq_refl)))].
    + pose proof(bvarBound_instantiate1 e2 a 0(proj2(ha a(or_introl eq_refl)))ltac:(simpl in hb;lia));lia.
    + exact hg.
    + exact hr.
Qed.
End Reading.
End ParameterTelescopeReading.
Print Assumptions ParameterTelescopeReading.instPisWith_read.
