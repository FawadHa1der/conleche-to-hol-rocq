(** Actual absolute field-universe checks bound the normalized telescope
    of every full nested constructor. Reopening is identified syntactically;
    no Pi-domain injectivity or inhabited continuation premise is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono FlatTeleAcc TupleTower U4Slots FieldInvariants
  SourceFrame SourceClaims ParameterContextBridge CheckedUniverseDomains SourceRetainedBounds
  NestedPosDeriv NestedPosShape NestedOrdinaryReadings SourceNestedReading SourceNestedRetainedTyping.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedRetainedBounds.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem checked:forall prog base n j cur kinds fields res trees,
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele prog base n j cur kinds fields res)trees->forall gamma,
  ParameterContextBridge.FramedType cval env phi gamma(base+j)cur->forall fvs tail s indexArgs sorts,
  openPisAtFvars n(closeTelescope fields(base+j)res)(base+j)=Some(fvs,tail)->
  checkStructFieldSortsI ops env(InductiveBlocks.levelIsProp s)false s(base+j)fvs indexArgs n=ret sorts->
  forall rho,Sat cval env phi gamma rho->Level_eval phi s<>0->
  TupleTowers.BoundS C M(Level_eval phi s)
    (TupleTowers.teleOfFields C M H cval env phi rho(FlatTelescopeAccessibility.readFields(base+j)fields)).
Proof.
  intros prog base n j cur kinds fields res trees deriv gamma typed fvs tail s indexArgs sorts opened checked rho satisfied positive.
  pose proof(SourceNestedRetainedTyping.framed C M H env model phi ops ctx normal
    prog base n j cur kinds fields res trees deriv gamma typed)as retained.
  pose proof(CheckedUniverseDomains.checked C M H env model phi ops infer sort n _ (base+j)fvs tail gamma rho s indexArgs sorts false
    opened retained satisfied checked positive)as bound.
  pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
  destruct(shape(proj1 typed))as[frames[result[kind_count field_count]]].
  assert(domains:FlatTelescopeAccessibility.readFields(base+j)(map fvarTypeD fvs)=
    FlatTelescopeAccessibility.readFields(base+j)fields).
  { apply(SourceRetainedBounds.opened_fields n _ (base+j)fvs tail opened)
      with(tail:=readAt(base+j+length fields)res).
    - split;[apply SourceFrame.wscoped_range;exact(proj1(proj1 retained))|exact(proj1(proj2(proj1 retained)))].
    - rewrite ConstructorFieldInvariants.readFields_length;exact field_count.
    - apply(ConstructorU4Slots.closeN_telescope fields(base+j)res(NestedOrdinaryReadings.frames_scoped _ _ frames)).
      rewrite field_count;apply SourceFrame.wscoped_range;exact(proj1 result). }
  rewrite domains in bound;exact bound.
Qed.
End Bounds.
End SourceNestedRetainedBounds.
Print Assumptions SourceNestedRetainedBounds.checked.
