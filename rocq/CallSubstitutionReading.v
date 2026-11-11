(** Semantic fidelity of the actual TargetCallWalk parallel substitution.
    Its computed valuation reads old variables through the substitution
    images and retains all newly opened telescope coordinates exactly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono CtorReturn ParameterReading ReplacementReading
  FreeReplacementReading ClassFieldFacts CallSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CallSubstitutionReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono
  WholeApplicationReading FreeVariableReplacementReading CallSubstitutionSyntax.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition ImageLaw b D s ds dt(source target:nat->V):=forall i,i<ds->
  (if i<?b then interp cval env phi target(readAt dt(s i))
   else target(dt-1-(i-b+D)))=source(ds-1-i).
Theorem read:forall b D s ds dt source target,
  (forall i,i<b->bvarBound(s i)=0)->ImageLaw b D s ds dt source target->
  forall e k rho rho',fvarRange e<=ds->bvarBound e<=k->
  ShiftFrame k rho source->ShiftFrame k rho' target->BoundFrame k rho rho'->
  interp cval env phi rho'(closeN dt k(substFvars b D s e))=interp cval env phi rho(closeN ds k e).
Proof.
  intros b D s ds dt source target closed images e;induction e;intros k rho rho' range bound left right same;
    cbn[substFvars closeN interp];try reflexivity.
  - symmetry;apply same;simpl in bound;lia.
  - specialize(images n ltac:(simpl in range;lia));destruct(n<?b)eqn:low.
    + apply Nat.ltb_lt in low;rewrite(interp_closeN_shift cval env phi(s n)dt(closed n low)k rho' target right).
      rewrite(left(ds-1-n));exact images.
    + cbn[closeN interp];rewrite(right(dt-1-(n-b+D))),(left(ds-1-n));exact images.
  - simpl in range,bound;rewrite(IHe1 k rho rho' ltac:(lia)ltac:(lia)left right same),
      (IHe2 k rho rho' ltac:(lia)ltac:(lia)left right same);reflexivity.
  - simpl in range,bound;rewrite(IHe1 k rho rho' ltac:(lia)ltac:(lia)left right same);apply lamV_congr;intros x hx.
    apply IHe2;try lia;[apply shiftFrame_push;exact left|apply shiftFrame_push;exact right|apply boundFrame_push;exact same].
  - simpl in range,bound;rewrite(IHe1 k rho rho' ltac:(lia)ltac:(lia)left right same);apply piV_congr;intros x hx.
    apply IHe2;try lia;[apply shiftFrame_push;exact left|apply shiftFrame_push;exact right|apply boundFrame_push;exact same].
  - simpl in range,bound;rewrite(IHe2 k rho rho' ltac:(lia)ltac:(lia)left right same);apply IHe3;try lia;
      [apply shiftFrame_push;exact left|apply shiftFrame_push;exact right|apply boundFrame_push;exact same].
  - rewrite(IHe k rho rho' range bound left right same);reflexivity.
Qed.
Theorem read_at:forall b D s ds dt source target,
  (forall i,i<b->bvarBound(s i)=0)->ImageLaw b D s ds dt source target->forall e,
  fvarRange e<=ds->bvarBound e=0->
  interp cval env phi target(readAt dt(substFvars b D s e))=interp cval env phi source(readAt ds e).
Proof.
  intros;eapply read;eauto;try(apply shiftFrame_zero);unfold BoundFrame;intros;lia.
Qed.
Definition frame b D s(target:nat->V)i:=if i<?b then
  interp cval env phi target(readAt D(s(b-1-i)))else target(D+i-b).
Lemma old_read:forall e d,Scoped d e->forall ys rho,
  interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(d+length ys)e)=interp cval env phi rho(readAt d e).
Proof.
  intros e d[range bound]ys rho;unfold readAt;rewrite closeN_add by lia;rewrite interp_liftN;apply interp_ext.
  apply ParameterTelescopeReading.shiftE_consList.
Qed.
Theorem frame_images:forall b D s,(forall i,i<b->Scoped D(s i))->forall ys target,
  ImageLaw b D s(b+length ys)(D+length ys)
    (HoleMonotonicity.consList ys(frame b D s target))(HoleMonotonicity.consList ys target).
Proof.
  intros b D s safe ys target i bound;unfold ImageLaw;destruct(i<?b)eqn:low.
  - apply Nat.ltb_lt in low;rewrite(old_read(s i)D(safe i low)ys target).
    rewrite ConstructorReturnReading.consList_high by lia.
    replace(b+length ys-1-i-length ys)with(b-1-i)by lia;unfold frame.
    assert((b-1-i<?b)=true)by(apply Nat.ltb_lt;lia);rewrite H.
    replace(b-1-(b-1-i))with i by lia;reflexivity.
  - apply Nat.ltb_ge in low;replace(D+length ys-1-(i-b+D))with(b+length ys-1-i)by lia.
    apply ConstructorReturnReading.consList_low;lia.
Qed.
Theorem substituted:forall b D s,(forall i,i<b->Scoped D(s i))->forall ys target e,
  fvarRange e<=b+length ys->bvarBound e=0->
  interp cval env phi(HoleMonotonicity.consList ys target)(readAt(D+length ys)(substFvars b D s e))=
  interp cval env phi(HoleMonotonicity.consList ys(frame b D s target))(readAt(b+length ys)e).
Proof.
  intros b D s safe ys target e range bound;apply read_at;[intros i low;exact(proj2(safe i low))|apply frame_images;exact safe|exact range|exact bound].
Qed.
Lemma erased_read:forall a b,ErasedEq a b->forall d rho,
  interp cval env phi rho(readAt d a)=interp cval env phi rho(readAt d b).
Proof.
  intros a b equal d rho;unfold readAt;rewrite <-(ClassFieldFacts.erased_close a d 0),<-(ClassFieldFacts.erased_close b d 0),equal;reflexivity.
Qed.
Theorem erased_substituted:forall b D s,(forall i,i<b->Scoped D(s i))->forall ys target e a,
  fvarRange e<=b+length ys->bvarBound e=0->ErasedEq a(substFvars b D s e)->
  interp cval env phi(HoleMonotonicity.consList ys target)(readAt(D+length ys)a)=
  interp cval env phi(HoleMonotonicity.consList ys(frame b D s target))(readAt(b+length ys)e).
Proof. intros b D s safe ys target e a range bound equal;rewrite(erased_read _ _ equal);apply substituted;assumption. Qed.
End Reading.
End CallSubstitutionReading.
Print Assumptions CallSubstitutionReading.substituted.
Print Assumptions CallSubstitutionReading.erased_substituted.
