(** A fitting argument spine supplies the full source context of an
    actually opened telescope residue. Opening also reconstructs the exact
    substitution and the values of the source parameter expressions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatTeleAcc HoleMono SourceContext ParameterContextBridge BlockParameterValues FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module OpenTelescopeContext.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceContext.
Lemma substitution:forall n e d fvs tail,openPisAtFvars n e d=Some(fvs,tail)->instPisWith fvs e=Some tail.
Proof.
  induction n;intros e d fvs tail ho;[cbn[openPisAtFvars]in ho;inversion ho;reflexivity|].
  destruct e;cbn[openPisAtFvars]in ho;try discriminate.
  destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[vs rest]|]eqn:hh;try discriminate;
    inversion ho;subst fvs tail;cbn[instPisWith];exact(IHn _ _ _ _ hh).
Qed.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem residual:forall n e d fvs tail,openPisAtFvars n e d=Some(fvs,tail)->forall gamma rho,
  ParameterContextBridge.FramedType cval env phi gamma d e->Sat cval env phi gamma rho->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields d(map fvarTypeD fvs))xs->
  exists gamma',ParameterContextBridge.FramedType cval env phi gamma'(d+n)tail /\
    Sat cval env phi gamma'(HoleMonotonicity.consList xs rho).
Proof.
  induction n;intros e d fvs tail ho gamma rho ht hs xs hf.
  - cbn[openPisAtFvars]in ho;inversion ho;subst fvs tail;destruct xs;[rewrite Nat.add_0_r;exists gamma;auto|contradiction].
  - destruct e;cbn[openPisAtFvars]in ho;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[vs rest]|]eqn:hh;try discriminate;
      inversion ho;subst fvs tail;destruct xs as[|x xs];[contradiction|].
    cbn[map fvarTypeD FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in hf;destruct hf as[hx hf].
    assert(hsat:Sat cval env phi(readAt d e1::gamma)(push x rho)).
    { destruct(ParameterContextBridge.domain cval env phi gamma d e1 e2 ht)as[_[_ hd]].
      destruct(hd rho hs)as[_[hw hty]];apply Sat_cons;repeat split;assumption. }
    destruct(IHn _ _ _ _ hh(readAt d e1::gamma)(push x rho)
      (ParameterContextBridge.open_equal cval env phi gamma d e1 e1 e2 ht ltac:(intros;reflexivity))hsat xs hf)as[gamma' hg].
    exists gamma';replace(d+S n)with(S d+n)by lia;exact hg.
Qed.
Theorem values:forall n e d fvs tail,openPisAtFvars n e d=Some(fvs,tail)->forall xs rho,
  length xs=n->map(fun a=>interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(d+n)a))fvs=xs.
Proof.
  intros n e d fvs tail ho xs rho hx;destruct(openPisAtFvars_vars _ _ _ _ _ ho)as[hlen hvars].
  rewrite <-(FormerReplacementReading.map_seq_nth Expr fvs(ESort LZero))at 1;rewrite map_map,hlen.
  transitivity(map(fun i=>nth i xs pt)(seq 0(length xs)));[|apply FormerReplacementReading.map_seq_nth].
  rewrite hx;apply map_ext_in;intros i hi;apply in_seq in hi.
  assert(hnth:nth_error fvs i=Some(nth i fvs(ESort LZero)))by(apply nth_error_nth';lia).
  destruct(hvars i _ hnth)as[ty he];rewrite he;cbn[readAt closeN interp].
  replace(0+(d+n-1-(d+i)))with(length xs-1-i)by lia;apply BlockParameterValues.consList_nth;lia.
Qed.
End Contexts.
End OpenTelescopeContext.
Print Assumptions OpenTelescopeContext.residual.
Print Assumptions OpenTelescopeContext.values.
