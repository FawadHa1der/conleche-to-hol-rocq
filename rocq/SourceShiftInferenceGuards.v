(** Inference-side depth renaming: actual eager-argument selection, sort
    checks, fresh binder opening and stored projection-type substitution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference SourceFrame SourceShift SourceShiftBulk SourceShiftCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftInferenceGuards.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Lemma eager_reduce:forall e p,CoreInference.isEagerReduce(shift p e)=CoreInference.isEagerReduce e.
Proof.
  intros;destruct e;cbn[shift CoreInference.isEagerReduce];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct e1;cbn[shift CoreInference.isEagerReduce];try reflexivity.
    + destruct(p<=?n);reflexivity.
    + destruct e1_1;cbn[shift CoreInference.isEagerReduce];try reflexivity;destruct(p<=?n);reflexivity.
Qed.
Theorem argument:forall env r,Shift env r ->forall p d a ta ty,p<=d ->Frame d ta ->Frame d ty ->
  CoreInference.defeqArg r env(S d)(shift p a)(shift p ta)(shift p ty)=CoreInference.defeqArg r env d a ta ty.
Proof.
  intros;unfold CoreInference.defeqArg;rewrite eager_reduce;destruct(CoreInference.isEagerReduce a);
    [apply eager_shift|apply equal_shift];assumption.
Qed.
Theorem sort:forall env r,Shift env r ->forall p d e,p<=d ->Frame d e ->
  CoreReduction.ensureSort r env(S d)(shift p e)=CoreReduction.ensureSort r env d e.
Proof.
  intros env r h p d e hpd he;unfold CoreReduction.ensureSort.
  eapply bind_same;[apply normal_shift;[exact h|exact hpd|exact he]|intros w hw].
  destruct w;cbn[shift];try reflexivity;destruct(p<=?n);reflexivity.
Qed.
Lemma opening:forall p d body ty,p<=d ->
  shift p(instantiate1 body(EFVar d ty)0)=instantiate1(shift p body)(EFVar(S d)(shift p ty))0.
Proof.
  intros;rewrite SourceShift.instantiate;cbn[shift];assert(h:(p<=?d)=true)by(apply Nat.leb_le;assumption);rewrite h;reflexivity.
Qed.
Definition ProjectionBodies env:=forall n i entry,Env_findProj env n i=Some entry ->hasFvar(pe_body entry)=false.
Theorem type_at:forall entry us args pe p,hasFvar(pe_body entry)=false ->
  CoreInference.typeAt entry us(map(shift p)args)(shift p pe)=shift p(CoreInference.typeAt entry us args pe).
Proof.
  intros entry us xs pe p h;unfold CoreInference.typeAt;rewrite <-(SourceShiftBulk.instantiate p
    (instantiateLevels(pe_levelParams entry)us(pe_body entry))(pe::rev xs)0).
  rewrite SourceShift.levels,(SourceShift.closed_self(pe_body entry)p h);cbn[map];rewrite map_rev;reflexivity.
Qed.
Theorem projection:forall env,ProjectionBodies env ->forall sn i pe te p,
  CoreInference.inferProjection env sn i(shift p pe)(shift p te)=mapResult(shift p)(CoreInference.inferProjection env sn i pe te).
Proof.
  intros env scopes sn i pe te p;unfold CoreInference.inferProjection;rewrite SourceShift.head.
  destruct(getAppFn te);cbn[shift mapResult];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct(Env_findProj env n i)as[entry|]eqn:hlookup;[|reflexivity].
    rewrite SourceShift.args,length_map;destruct(Name_eqb n sn&&(length(getAppArgs te)=?pe_numParams entry)&&
      (length l=?length(pe_levelParams entry)));[|reflexivity].
    unfold guard;destruct(MajorPreparation.MajorPreparation.entryFireOk entry l);[|reflexivity].
    cbn[bind ret mapResult];f_equal;apply type_at;apply(scopes n i entry hlookup).
Qed.
End SourceShiftInferenceGuards.
Print Assumptions SourceShiftInferenceGuards.projection.
Print Assumptions SourceShiftInferenceGuards.argument.
