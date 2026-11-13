(** A canonical constructor result headed by a hole consumes exactly the
    raw parameter prefix. The remaining index syntax is preserved before
    tuple encoding, without any injectivity assumption on semantic types. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenTyping
  ReplacementSpines ReplacementReading ParameterResultReading.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalResultArguments.
Import BlockInstallation BlockPositivity OpenTyping ReplacementSpines WholeApplicationReading.
Lemma canon_image:forall names us np c levels h,nestCanonSub names us np c levels=Some h->exists i ty,h=EFVar i ty.
Proof.
  intros names us np c levels h found;unfold nestCanonSub in found.
  destruct(InductiveBlocks.levelListEq levels us);try discriminate.
  destruct(InductiveBlocks.findNameIdx names c);inversion found;eauto.
Qed.
Theorem replaced:forall e name levels,getAppFn e=EConst name levels->
  forall f b np d k i,(forall c us h,f c us=Some h->exists j ty,h=EFVar j ty)->
  getAppFn(closeN d k(replaceApps f b np e))=EBVar i->
  np<=length(getAppArgs e) /\
  getAppArgs(closeN d k(replaceApps f b np e))=
    map(fun a=>closeN d k(replaceApps f b np a))(skipn np(getAppArgs e)).
Proof.
  induction e;intros name levels head f b np d k i images reached;try discriminate.
  - cbn[replaceApps]in reached|-*.
    destruct(appHole f b np(EConst n l))as[h|]eqn:hit.
    + destruct(appHole_origin _ _ _ _ _ hit)as[c[us[ph selected]]].
      destruct(images _ _ _ selected)as[j[ty ->]].
      pose proof(proj2(phApp_shape _ _ _ _ _ ph))as count;cbn[getAppArgs length]in count;subst np.
      cbn[closeN getAppArgs length skipn map];auto.
    + discriminate.
  - cbn[replaceApps]in reached|-*.
    destruct(appHole f b np(EApp e1 e2))as[h|]eqn:hit.
    + destruct(appHole_origin _ _ _ _ _ hit)as[c[us[ph selected]]].
      destruct(images _ _ _ selected)as[j[ty ->]].
      pose proof(proj2(phApp_shape _ _ _ _ _ ph))as count.
      rewrite <-count,skipn_all;cbn[closeN getAppArgs map];auto.
    + cbn[closeN getAppFn]in reached.
      destruct(IHe1 _ _ head f b np d k i images reached)as[enough args].
      cbn[closeN getAppArgs];split;[rewrite length_app;cbn[length];lia|].
      rewrite args,skipn_app.
      replace(np-length(getAppArgs e1))with 0 by lia;cbn[skipn];rewrite map_app;reflexivity.
Qed.
End CanonicalResultArguments.
Print Assumptions CanonicalResultArguments.replaced.
