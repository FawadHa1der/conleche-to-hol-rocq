(** U4 gives ordinary-domain agreement for a full nested telescope.
    This inspects actual selected field derivations and their retained
    normal forms; no flat-kind restriction or raw-domain invariance is
    used. Together with the extracted bounds this builds real supports. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping HoleMono HoleAcc FlatPosMono TeleAcc FlatTeleAcc FieldWalkFacts U4Slots FieldInvariants BoundInvariant
  SourceFrame SourceClaims SourceFramedReading NestedPosDeriv NestedPosShape SourceNestedReading
  NestedTeleFields NestedAccMotive NestedTelescopeAcc NestedTelescopeBounds.
Import ListNotations.
Unset Implicit Arguments.
Module NestedOrdinaryReadings.
Import BlockInstallation BlockPositivity OpenTyping NestedPositivity.
Lemma frames_scoped:forall d fields,NestedPosShape.FieldsFrame d fields->ConstructorU4Slots.FieldsScoped d fields.
Proof.
  intros d fields;revert d;induction fields as[|nf fields ih];intros d framed;[exact I|].
  split;[apply SourceFramedReading.scope;exact(proj1 framed)|apply ih;exact(proj2 framed)].
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem ordinary:forall prog n cur kinds fields res trees,
  PosD ops env ctx(tele prog(hiAt ctx(length prog))n 0 cur kinds fields res)trees->
  SourceFrame.Frame(hiAt ctx(length prog))cur->
  ConstructorFieldWalk.U4 kinds n(closeTelescope fields(hiAt ctx(length prog))res)->
  TelescopeAccessibility.OrdinaryReadings C M H cval env phi(hiAt ctx(length prog)-ctxNumParams ctx)
    (ConstructorFieldInvariants.ordOf kinds)0(FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))fields).
Proof.
  intros prog n cur kinds fields res trees deriv framed unused l f found tag rho rho' agree;cbn in tag,agree.
  pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
  cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
  destruct(shape framed)as[frames[result[kinds_count fields_count]]].
  pose proof(frames_scoped _ _ frames)as scoped.
  assert(inside:l<length fields).
  { rewrite <-(ConstructorFieldInvariants.readFields_length fields(hiAt ctx(length prog)));apply nth_error_Some;rewrite found;discriminate. }
  destruct(nth_error fields l)as[nf|]eqn:selected;[|apply nth_error_None in selected;lia].
  pose proof(ConstructorFieldInvariants.readFields_nth fields(hiAt ctx(length prog))l nf selected)as reading.
  rewrite found in reading;inversion reading;subst f.
  pose proof(NestedTeleFields.selected ops env ctx _ _ deriv)as selected_deriv;cbn[NestedTeleFields.Selected]in selected_deriv;
    rewrite Nat.add_0_r in selected_deriv.
  destruct(selected_deriv l nf selected)as[a[kind[visits[kind_found step]]]].
  assert(kind_ordinary:kind=Ordinary).
  { unfold ConstructorFieldInvariants.ordOf in tag;rewrite(nth_error_nth kinds l Ordinary kind_found)in tag.
    destruct kind;try discriminate;reflexivity. }
  apply(HoleMonotonicity.interp_noBVar cval env phi _
    (fun i=>HoleMonotonicity.closedHoles(hiAt ctx(length prog)+l)(ctxNumParams ctx)(hiAt ctx(length prog))i\/
      ConstructorFieldInvariants.Ignored kinds l i)).
  - apply PositivityBoundInvariant.noBVar_or.
    + apply HoleMonotonicity.readAt_noBVar with(names:=ctxNames ctx).
      * exact(proj1(ConstructorFieldInvariants.fieldsScoped_nth fields(hiAt ctx(length prog))l nf scoped selected)).
      * exact(proj2(ConstructorFieldInvariants.fieldsScoped_nth fields(hiAt ctx(length prog))l nf scoped selected)).
      * exact(NestedPosShape.ordinary ops env ctx _ _ step kind_ordinary).
    + eapply ConstructorFieldInvariants.u4_ignored;[exact scoped| |exact fields_count|exact unused|exact selected].
      rewrite fields_count;apply SourceFrame.wscoped_range;exact(proj1 result).
  - assert(hi:hiAt ctx(length prog)=ctxNumParams ctx+(hiAt ctx(length prog)-ctxNumParams ctx))by(unfold hiAt;lia).
    rewrite hi;apply ConstructorFieldInvariants.tagr_agrees;exact agree.
Qed.
Theorem support:forall prog n cur kinds fields res trees,
  PosD ops env ctx(tele prog(hiAt ctx(length prog))n 0 cur kinds fields res)trees->
  SourceFrame.Frame(hiAt ctx(length prog))cur->
  ConstructorFieldWalk.U4 kinds n(closeTelescope fields(hiAt ctx(length prog))res)->
  forall w q r,NestedTelescopeAcc.Steps C M H env model phi ctx w prog(hiAt ctx(length prog))fields q r->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w r(FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))fields)->
  exists bound,(forall rho,HoleAccessibility.SmallAt C M w(bound rho))/\
    (forall rho rho',TelescopeAccessibility.TAgr(hiAt ctx(length prog)-ctxNumParams ctx)
      (ConstructorFieldInvariants.ordOf kinds)0 rho rho'->bound rho=bound rho')/\
    forall rho,r rho rho->forall xs,
      HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))fields)xs->
      exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(bound rho)/\
        (forall b,P.mem C b B->HoleAccessibility.Adm q(g b)/\HoleAccessibility.Holds C M H rho(g b))/\
        forall rho',r rho rho'->(forall b,P.mem C b B->HoleAccessibility.Holds C M H rho'(g b))->
          HoleMonotonicity.SpineFit cval env phi rho'(FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))fields)xs.
Proof.
  intros prog n cur kinds fields res trees deriv framed unused w q r steps domains.
  destruct(NestedTelescopeBounds.extract C M H env model phi ctx w fields prog(hiAt ctx(length prog))q r steps domains)
    as[af[invariants[small accessible]]].
  pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
  cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
  destruct(shape framed)as[frames[result[kinds_count fields_count]]].
  assert(uniform:forall l rho rho',TelescopeAccessibility.TAgr(hiAt ctx(length prog)-ctxNumParams ctx)
    (ConstructorFieldInvariants.ordOf kinds)l rho rho'->af l rho=af l rho').
  { apply(NestedTelescopeBounds.uniform C M ctx prog fields kinds res af invariants).
    - exact(frames_scoped _ _ frames).
    - rewrite fields_count;apply SourceFrame.wscoped_range;exact(proj1 result).
    - rewrite fields_count;exact unused. }
  pose proof(ordinary prog n cur kinds fields res trees deriv framed unused)as readings.
  exists(TelescopeAccessibility.teleBound C M H cval env phi w(ConstructorFieldInvariants.ordOf kinds)af 0
    (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))fields)).
  split;[intros rho positive;apply(TelescopeAccessibility.teleBound_mem C M H);exact positive|split].
  - apply(TelescopeAccessibility.teleBound_agr C M H cval env phi w(hiAt ctx(length prog)-ctxNumParams ctx)
      (ConstructorFieldInvariants.ordOf kinds)af uniform);exact readings.
  - exact(TelescopeAccessibility.teleBound_support C M H cval env phi w(hiAt ctx(length prog)-ctxNumParams ctx)
      (ConstructorFieldInvariants.ordOf kinds)af uniform _ 0 q r readings accessible).
Qed.
End Reading.
End NestedOrdinaryReadings.
Print Assumptions NestedOrdinaryReadings.support.
