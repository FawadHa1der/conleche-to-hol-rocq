(** Inversion of an executed constructor-list positivity derivation.
    Every selected row retains the actual inference, sort, telescope and
    result checks, including the source's full nested derivation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorWalk.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Walk.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition Checked prog hi us ds names holes(cv:ConstantVal)(nf:nat):Prop:=
  Name_nodup(cv_lparams cv)=true /\exists crest ty sv kinds fields res trees,
    nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest/\
    opInfer ops env hi crest=ret ty/\opEnsureSort ops env hi ty=ret sv/\
    PosD ops env ctx(tele prog hi nf 0 crest kinds fields res)trees/\
    existsb(fun i=>negb(kindOrdinary(nth i kinds Ordinary))&&structUsedLater(closeTelescope fields hi res)0 i)(seq 0 nf)=false/\
    nestResHead res=true/\forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)hi e))(getAppArgs res)=true.
Definition Rows j:=match j with
  |ctors prog hi us ds names holes cs=>forall cv nf,In(cv,nf)cs->Checked prog hi us ds names holes cv nf
  |_=>True end.
Theorem selected:forall j ts,PosD ops env ctx j ts->Rows j.
Proof.
  intros j ts deriv;induction deriv;cbn[Rows];try exact I.
  - intros cv nf impossible;contradiction.
  - intros cv' nf'[equal|member].
    + inversion equal;subst cv' nf';split;[exact H|].
      exists crest,ty,sv,ks,nds,cur,ts;repeat split;assumption.
    + exact(IHderiv2 cv' nf' member).
Qed.
End Walk.
End NestedConstructorWalk.
Print Assumptions NestedConstructorWalk.selected.
