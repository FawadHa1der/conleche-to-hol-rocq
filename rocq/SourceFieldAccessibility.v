(** The accepted field walk is accessible on its actual annotated source
    contexts. Normal-field equality comes from contextual source reductions;
    every recursive binder carries its satisfied telescope context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc HoleMono HoleAcc TeleAcc FieldWalkFacts FlatTeleAcc NormalTeleAcc
  SourceClaims SourceFramedReading SourceFlatReading SourceFlatAccessibility.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFieldAccessibility.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk.
Module HM:=HoleMonotonicity.
Module HA:=HoleAccessibility.
Module FA:=FlatPositivityAcc.
Module FT:=FlatTelescopeAccessibility.
Module NT:=NormalTelescopeAccessibility.
Module TA:=TelescopeAccessibility.
Module SR:=SourceFramedReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation On:=(SR.On env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem field_equal:forall ctx prog n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest->forall r,On r dep e->
  NT.FieldsEqOn C M H cv env phi r(FT.readFields dep ads)(FT.readFields dep nds).
Proof.
  intros ctx prog n dep e kinds ads nds rest hd;induction hd;intros r hreading;[exact I|].
  split.
  - exact(SourceFlatReading.related env model phi ops normal ctx prog dep 0 a kind nf H0 r(SR.domain env model phi r dep a b hreading)).
  - apply IHhd;exact(SR.open_pi env model phi r dep a b hreading).
Qed.
Context(OccChoice:P.Meta(V->@HA.Occ V)).
Theorem inputs:forall ctx prog n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest->hiAt ctx(length prog)<=dep->forall w q r,
  FA.AccHoleFrame ctx prog dep q r->On r dep e->(w<>0->HA.PtFreeOn C M H q r)->
  FT.FieldsBoundOn C M H cv env phi w r(FT.readFields dep ads)->
  TA.TeleAccP C M H cv env phi w(FT.walkBounds C M H cv env phi w dep nds)0 q r(FT.readFields dep ads).
Proof.
  intros ctx prog n dep e kinds ads nds rest hd;induction hd;intros hdepth w q r hframe hreading hfree hbound;[exact I|].
  destruct(SourceFlatAccessibility.flat C M H env model phi ops normal OccChoice ctx prog dep 0 a kind nf H0 hdepth w q r hframe
    (SR.domain env model phi r dep a b hreading)hfree)as[hacc hpt].
  cbn[FT.readFields TA.TeleAccP FT.walkBounds];split;[exact hacc|split].
  - intros rho rho0 hr;apply(FA.fieldBound_small C M H cv env phi).
  - split.
    + intros rho rho0 hr hw;exact(proj1(hbound rho rho0 hr hw)).
    + pose proof(IHhd ltac:(lia)w(HA.shiftQ q)(HA.underBoth C M H cv env phi r(readAt dep a))
        (FA.accHoleFrame_under C M H cv env phi ctx prog dep q r(readAt dep a)hdepth hframe)
        (SR.open_pi env model phi r dep a b hreading)
        (fun hw=>HA.ptFree_underBoth C M H cv env phi q r(readAt dep a)(hfree hw))
        (FT.fieldsBoundOn_tail C M H cv env phi w r(readAt dep a)(FT.readFields(S dep)ads)hbound))as ht.
      eapply FT.teleAccP_reindex;[|exact ht];intros i rho;simpl;reflexivity.
Qed.
Theorem normals:forall ctx prog n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest->hiAt ctx(length prog)<=dep->forall w q r,
  FA.AccHoleFrame ctx prog dep q r->On r dep e->(w<>0->HA.PtFreeOn C M H q r)->
  FT.FieldsBoundOn C M H cv env phi w r(FT.readFields dep ads)->
  TA.TeleAccP C M H cv env phi w(FT.walkBounds C M H cv env phi w dep nds)0 q r(FT.readFields dep nds).
Proof.
  intros ctx prog n dep e kinds ads nds rest hd hdepth w q r hframe hreading hfree hbound.
  eapply NT.teleAccP_fieldsEq;[exact(field_equal ctx prog n dep e kinds ads nds rest hd r hreading)|].
  exact(inputs ctx prog n dep e kinds ads nds rest hd hdepth w q r hframe hreading hfree hbound).
Qed.
End Reading.
End SourceFieldAccessibility.
Print Assumptions SourceFieldAccessibility.normals.
