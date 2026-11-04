(** Syntax-side reduction and equality guards commute with the source's
    annotated fvar shift. Stored delta values are fixed by their actual
    declaration closure guard. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreLiterals CoreReduction CoreCertificates CoreDefEq
  SourceScopes SourceLiteral SourceShift.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftReduction.
Import BlockInstallation CoreLiterals SourceShift.
Lemma spine:forall xs p t e,shift p(IotaExecution.instSpine xs t e)=IotaExecution.instSpine(map(shift p)xs)t(shift p e).
Proof.
  induction xs as[|a xs ih];intros;cbn[IotaExecution.instSpine map];[reflexivity|rewrite ih,SourceShift.instantiate;reflexivity].
Qed.
Lemma residual:forall xs e p,IotaExecution.piResidual(shift p e)(map(shift p)xs)=option_map(shift p)(IotaExecution.piResidual e xs).
Proof.
  induction xs as[|a xs ih];intros e p;[reflexivity|].
  destruct e;cbn[shift IotaExecution.piResidual map option_map];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - rewrite <-SourceShift.instantiate;apply ih.
Qed.
Lemma hint:forall env e p,CoreReduction.headHint env(shift p e)=CoreReduction.headHint env e.
Proof. intros;unfold CoreReduction.headHint;rewrite SourceShift.head;destruct(getAppFn e);cbn[shift];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma unfoldable:forall env e p,CoreReduction.unfoldableHead env(shift p e)=CoreReduction.unfoldableHead env e.
Proof. intros;unfold CoreReduction.unfoldableHead;rewrite SourceShift.head;destruct(getAppFn e);cbn[shift];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma constructor:forall env e p,MajorPreparation.isCtorApp env(shift p e)=MajorPreparation.isCtorApp env e.
Proof. intros;unfold MajorPreparation.isCtorApp;rewrite SourceShift.head;destruct(getAppFn e);cbn[shift];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma eta_shape:forall env e p,CoreCertificates.etaCtorShape env(shift p e)=CoreCertificates.etaCtorShape env e.
Proof.
  intros;unfold CoreCertificates.etaCtorShape;rewrite SourceShift.head,SourceShift.args,length_map.
  destruct(getAppFn e);cbn[shift];try reflexivity;destruct(p<=?n);reflexivity.
Qed.
Theorem delta:forall env,SourceScopes.Scoped env ->forall e p,
  CoreReduction.unfoldDefinition env(shift p e)=option_map(shift p)(CoreReduction.unfoldDefinition env e).
Proof.
  intros env scoped e p;unfold CoreReduction.unfoldDefinition;rewrite SourceShift.head;destruct(getAppFn e);cbn[shift option_map];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct(Env_find env n)as[ci|]eqn:hfind;[destruct ci|];try reflexivity.
    destruct(length l=?length(cv_lparams val));[|reflexivity].
    cbn[option_map];rewrite SourceShift.args,SourceShift.apps,SourceShift.levels.
    destruct(SourceScopes.definition_scope env scoped n val value hint0 hfind)as[_[hv _]].
    rewrite SourceShift.closed_self by exact hv;reflexivity.
Qed.
Lemma raw_nat:forall e p,rawNatLit(shift p e)=rawNatLit e.
Proof. intros;destruct e;cbn[shift rawNatLit];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma nat_constructor:forall n p,shift p(natLitToConstructor n)=natLitToConstructor n.
Proof. intros;apply SourceShift.closed_self;exact(proj1(SourceLiteral.nat_closed n)). Qed.
Lemma string_constructor:forall str p,shift p(strLitToConstructor str)=strLitToConstructor str.
Proof. intros;apply SourceShift.closed_self;exact(proj1(SourceLiteral.str_closed str)). Qed.
Lemma literal_nat:forall env e p,litToCtorIfNat env(shift p e)=shift p(litToCtorIfNat env e).
Proof.
  intros;destruct e;cbn[shift litToCtorIfNat];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct l;[destruct(natLitSupported env);[symmetry;apply nat_constructor|reflexivity]|reflexivity].
Qed.
Lemma neutral:forall e p,CoreCertificates.ioNeutral(shift p e)=CoreCertificates.ioNeutral e.
Proof. intros;unfold CoreCertificates.ioNeutral;rewrite SourceShift.head;destruct(getAppFn e);cbn[shift];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma projection_head:forall e p,CoreDefEq.headIsProj(shift p e)=CoreDefEq.headIsProj e.
Proof. intros;unfold CoreDefEq.headIsProj;rewrite SourceShift.head;destruct(getAppFn e);cbn[shift];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma zero:forall e p,CoreDefEq.isNatZero(shift p e)=CoreDefEq.isNatZero e.
Proof. intros;destruct e;cbn[shift CoreDefEq.isNatZero];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma literal:forall e p,CoreDefEq.isLit(shift p e)=CoreDefEq.isLit e.
Proof. intros;destruct e;cbn[shift CoreDefEq.isLit];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma bool_true:forall e p,CoreDefEq.isBoolTrue(shift p e)=CoreDefEq.isBoolTrue e.
Proof. intros;destruct e;cbn[shift CoreDefEq.isBoolTrue];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma predecessor:forall e p,CoreDefEq.natPred(shift p e)=option_map(shift p)(CoreDefEq.natPred e).
Proof.
  intros;destruct e;cbn[shift CoreDefEq.natPred option_map];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct e1;cbn[shift CoreDefEq.natPred option_map];try reflexivity.
    + destruct(p<=?n);reflexivity.
    + destruct l;[destruct(Name_eqb n natSuccName);reflexivity|reflexivity].
  - destruct l;[destruct n;reflexivity|reflexivity].
Qed.
End SourceShiftReduction.
Print Assumptions SourceShiftReduction.delta.
Print Assumptions SourceShiftReduction.residual.
