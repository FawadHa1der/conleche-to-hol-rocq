(** Full nested positivity monotonicity over the constructed persistent
    signed foundation. All stored family laws, named universe identities
    and actual checker services are extracted from proved invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceKnot SourcePropExecution SourceInstalledInvariant
  NestedPosDeriv StoredFormerLevels StoredPresentationVisibility SourceSignedContext SourceNestedMonotonicity.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedNestedMono.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot.
Section Monotonicity.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx).
Variable foundation:SourceSignedContext.Holds C M H env(em_cval model)ctx.
Hypothesis root:NestedPositivity.RootOk ctx.
Theorem checked: (forall f,SourceKnot.Sound env model phi(pureKnot mode f))->
  forall j trees,NestedPositivity.PosD(opsAt mode fuel)env ctx j trees->
  SourceNestedMonotonicity.Result C M H env model phi mode fuel ctx j.
Proof.
  intros calls j trees deriv.
  eapply(SourceNestedMonotonicity.derived C M H TupleExt TreeMeta env model phi mode fuel ctx
    (StoredPresentationVisibility.presentations C M H env(em_cval model)
      (SourceSignedContext.recorded C M H env(em_cval model)ctx foundation))
    (SourceSignedContext.coverage C M H env(em_cval model)ctx foundation)
    (SourceSignedContext.signatures C M H env(em_cval model)ctx foundation)
    (SourceSignedContext.syntax C M H env(em_cval model)ctx foundation)
    (SourceSignedContext.readings C M H env(em_cval model)ctx foundation));[|exact root| | | | | |exact deriv].
  - intros datum recorded m bound cv caps found;exact(StoredFormerLevels.named env(em_cval model)datum
      (SourceSignedContext.levels C M H env(em_cval model)ctx foundation datum recorded)m cv caps bound found).
  - intros f;exact(SourceKnot.infer_sound env model phi(pureKnot mode f)(calls f)).
  - intros f;exact(SourceKnot.defeq_sound env model phi(pureKnot mode f)(calls f)).
  - intros f;exact(SourceKnot.eager_sound env model phi(pureKnot mode f)(calls f)).
  - intros d ty u run;apply SourcePropExecution.ensure_sort in run.
    exact(SourceKnot.whnf_sound env model phi(pureKnot mode fuel)(calls fuel)d ty(ESort u)run).
  - exact(SourceKnot.whnf_sound env model phi(pureKnot mode fuel)(calls fuel)).
Qed.
Theorem installed:SourceInstalledInvariant.Holds C M H env model->verifiedChecks mode=true->
  forall j trees,NestedPositivity.PosD(opsAt mode fuel)env ctx j trees->
  SourceNestedMonotonicity.Result C M H env model phi mode fuel ctx j.
Proof.
  intros invariant verified;apply checked;intro f.
  exact(SourceInstalledInvariant.core C M H env model invariant phi f mode verified).
Qed.
End Monotonicity.
End SourceSignedNestedMono.
Print Assumptions SourceSignedNestedMono.installed.
