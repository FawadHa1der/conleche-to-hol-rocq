(** U4 gives ordinary-domain agreement for a full nested telescope.
    This inspects actual selected field derivations and their retained
    normal forms; no flat-kind restriction or raw-domain invariance is
    used. Together with the extracted bounds this builds real supports. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping HoleMono HoleAcc FlatPosMono TeleAcc FlatTeleAcc FieldWalkFacts U4Slots FieldInvariants BoundInvariant
  SourceFrame SourceClaims SourceFramedReading NestedPosDeriv NestedPosShape SourceNestedReading
  NestedTeleFields NestedAccMotive NestedTelescopeAcc NestedTelescopeBounds NestedOrdinaryReadings
  TelescopeMaskedBounds NestedFiniteScope NestedFiniteBounds NestedFiniteReadings.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFiniteSupport.
Import BlockInstallation BlockPositivity OpenTyping NestedPositivity.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem support:forall prog n cur kinds fields res trees,
  PosD ops env ctx(tele prog(hiAt ctx(length prog))n 0 cur kinds fields res)trees->
  SourceFrame.Frame(hiAt ctx(length prog))cur->
  ConstructorFieldWalk.U4 kinds n(closeTelescope fields(hiAt ctx(length prog))res)->
  forall w q r,NestedTelescopeAcc.Steps C M H env model phi ctx w prog(hiAt ctx(length prog))fields q r->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w r(FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))fields)->
  exists bound,(forall rho,HoleAccessibility.SmallAt C M w(bound rho))/\
    (forall rho rho',(forall i,TelescopeMaskedBounds.ParamPos(hiAt ctx(length prog))(ctxNumParams ctx)i->rho i=rho' i)->bound rho=bound rho')/\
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
    - exact(NestedOrdinaryReadings.frames_scoped _ _ frames).
    - rewrite fields_count;apply SourceFrame.wscoped_range;exact(proj1 result).
    - rewrite fields_count;exact unused. }
  pose proof(NestedOrdinaryReadings.ordinary C M H env model phi ops ctx normal prog n cur kinds fields res trees deriv framed unused)as readings.
  pose proof(NestedFiniteReadings.ordinary C M H env model phi ops ctx normal prog n cur kinds fields res trees deriv framed unused)as finite_readings.
  assert(finite:forall l rho rho',TelescopeMaskedBounds.Agree
    (TelescopeMaskedBounds.ParamPos(hiAt ctx(length prog))(ctxNumParams ctx))
    (ConstructorFieldInvariants.ordOf kinds)l rho rho'->af l rho=af l rho').
  { apply(NestedFiniteBounds.uniform C M ctx prog fields kinds res af invariants).
    - exact(NestedOrdinaryReadings.frames_scoped _ _ frames).
    - rewrite fields_count;apply SourceFrame.wscoped_range;exact(proj1 result).
    - rewrite fields_count;exact unused. }
  exists(TelescopeAccessibility.teleBound C M H cval env phi w(ConstructorFieldInvariants.ordOf kinds)af 0
    (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))fields)).
  split;[intros rho positive;apply(TelescopeAccessibility.teleBound_mem C M H);exact positive|split].
  - intros rho rho' equal;apply(TelescopeMaskedBounds.bound C M H cval env phi w
      (TelescopeMaskedBounds.ParamPos(hiAt ctx(length prog))(ctxNumParams ctx))
      (ConstructorFieldInvariants.ordOf kinds)af finite _ 0 finite_readings rho rho').
    intros i;split;[lia|intros _ selected;apply equal;rewrite Nat.sub_0_r in selected;exact selected].
  - exact(TelescopeAccessibility.teleBound_support C M H cval env phi w(hiAt ctx(length prog)-ctxNumParams ctx)
      (ConstructorFieldInvariants.ordOf kinds)af uniform _ 0 q r readings accessible).
Qed.
End Reading.
End NestedFiniteSupport.
Print Assumptions NestedFiniteSupport.support.
