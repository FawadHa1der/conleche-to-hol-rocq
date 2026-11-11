(** Full nested retained literal guards come from actual crest inference
    and absolute domain checks, without requiring an inhabited telescope.
    Container kinds do not alter the residual-opening argument. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  FlatTeleAcc U4Slots FieldInvariants SourceFrame SourceFramedReading SourceRetainedBounds SourceDatumLiterals SourceLiteralInputs
  NestedPosDeriv NestedPosShape NestedRetainedFrames NestedRootData NestedAbsoluteData.
Import ListNotations.
Unset Implicit Arguments.
Module NestedLiteralInputs.
Import BlockInstallation BlockPositivity OpenTyping NestedPositivity.
Section Input.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition Residual j:=match j with
 |tele _ _ _ _ cur _ _ res=>SourceLiteralInputs.guarded env cur=true->SourceLiteralInputs.guarded env res=true
 |_=>True end.
Theorem residual:forall j trees,PosD ops env ctx j trees->Residual j.
Proof.
  intros j trees deriv;induction deriv;cbn[Residual];try exact I.
  - intros;assumption.
  - intro guarded;unfold SourceLiteralInputs.guarded in guarded;cbn[SourceLiteralInputs.scan]in guarded.
    apply andb_true_iff in guarded as[head body];apply IHderiv2.
    apply SourceLiteralInputs.instantiate;[exact body|reflexivity].
Qed.
Hypothesis infer_inputs:forall d e ty,opInfer ops env d e=ret ty->SourceLiteralInputs.guarded env e=true.
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceFrame.Frame d e->
  SourceFrame.Frame d nf/\SourceFrame.LeavesSub nf e.
Lemma normal_frame:forall d e nf,opWhnf ops env d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf.
Proof. intros;exact(proj1(normal d e nf H H0)). Qed.
Lemma fields_scoped:forall d fs,NestedPosShape.FieldsFrame d fs->ConstructorU4Slots.FieldsScoped d fs.
Proof.
  intros d fs;revert d;induction fs;intros d frames;[exact I|].
  split;[exact(SourceFramedReading.scope d a(proj1 frames))|exact(IHfs(S d)(proj2 frames))].
Qed.
Theorem datum:forall holes d,NestedRootData.Checked ops env ctx holes d->
  SourceFrame.Frame(hiAt ctx 0)(NestedRootData.crest d)->NestedAbsoluteData.Checked ops env ctx d->
  forall e,In e(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)++
    map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)))->SourceLiteralInputs.guarded env e=true.
Proof.
  intros holes d[unique[crest_run[ty[sv[trees[infer[sort[deriv rest]]]]]]]]frame absolute e selected.
  destruct absolute as[fvs[tail[sorts[levels[opened checked]]]]].
  pose proof(NestedPosShape.telescope ops env ctx normal_frame _ _ deriv)as shape.
  cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
  destruct(shape frame)as[frames[result[kind_count count]]].
  pose proof(NestedRetainedFrames.derived ops env ctx normal _ _ deriv)as retained.
  cbn[NestedRetainedFrames.Result]in retained;rewrite Nat.add_0_r in retained.
  pose proof(proj1(retained frame))as retained_frame.
  assert(domains:FlatTelescopeAccessibility.readFields(hiAt ctx 0)(map fvarTypeD fvs)=
    FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
  { apply(SourceRetainedBounds.opened_fields _ _ _ _ _ opened)with(tail:=readAt(hiAt ctx 0+length(NestedRootData.fields d))(NestedRootData.result d)).
    - exact(SourceFramedReading.scope _ _ retained_frame).
    - rewrite ConstructorFieldInvariants.readFields_length;exact count.
    - apply(ConstructorU4Slots.closeN_telescope _ _ _(fields_scoped _ _ frames)).
      rewrite count;apply SourceFrame.wscoped_range;exact(proj1 result). }
  apply in_app_iff in selected as[selected|selected].
  - rewrite <-domains in selected;apply(SourceDatumLiterals.read_fields env(map fvarTypeD fvs)(hiAt ctx 0));[|exact selected].
    intros t member;apply in_map_iff in member as[fv[<- inside]];apply In_nth_error in inside as[j hj].
    apply(SourceDatumLiterals.field_checks ops env infer_inputs _ _ _ _ _ _ _ _ checked j fv);[|exact hj].
    rewrite <-(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened));apply nth_error_Some;rewrite hj;discriminate.
  - apply in_map_iff in selected as[arg[<- inside]].
    unfold SourceLiteralInputs.guarded,readAt;rewrite SourceLiteralInputs.close.
    eapply forallb_forall;[apply SourceLiteralInputs.app_args;exact(residual _ _ deriv(infer_inputs _ _ _ infer))|exact inside].
Qed.
End Input.
End NestedLiteralInputs.
Print Assumptions NestedLiteralInputs.datum.
