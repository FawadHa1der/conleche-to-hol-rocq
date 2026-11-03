(** Recover every constructor check at its exact member/local position,
    and compute its parameter prefix from the retained declaration. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity CtorCheckFacts FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorGroupFacts.
Import BlockInstallation.
Definition parameterBody np cv:=InductiveBlocks.mkPis
  (skipn np(fst(InductiveBlocks.piBinders(cv_type cv))))(snd(InductiveBlocks.piBinders(cv_type cv))).
Lemma stripPis_piBinders:forall n e ds body,InductiveBlocks.stripPis n e=Some(ds,body)->
  fst(InductiveBlocks.piBinders e)=ds++fst(InductiveBlocks.piBinders body).
Proof.
  induction n;intros e ds body hs;cbn[InductiveBlocks.stripPis]in hs.
  - inversion hs;reflexivity.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[fs tail]|]eqn:ht;try discriminate.
    inversion hs;subst;cbn[InductiveBlocks.piBinders fst];destruct(InductiveBlocks.piBinders e2)as[bs last]eqn:hp.
    cbn[fst];pose proof(IHn e2 fs body ht)as hi;rewrite hp in hi;cbn[fst]in hi;rewrite hi;reflexivity.
Qed.
Lemma stripPis_prefix:forall n e,n<=length(fst(InductiveBlocks.piBinders e))->
  InductiveBlocks.stripPis n e=Some(firstn n(fst(InductiveBlocks.piBinders e)),
    InductiveBlocks.mkPis(skipn n(fst(InductiveBlocks.piBinders e)))(snd(InductiveBlocks.piBinders e))).
Proof.
  intros n e;rewrite <-(InductiveBlocks.piBinders_rebuild e)at 2;generalize(InductiveBlocks.piBinders e);intros[ds body]hn.
  cbn[fst snd]in *;revert ds hn;induction n;intros[|a ds]hn;cbn[InductiveBlocks.stripPis InductiveBlocks.mkPis firstn skipn];try reflexivity;[simpl in hn;lia|].
  rewrite IHn by(simpl in hn;lia);reflexivity.
Qed.
Theorem checkSumCtor_parameters:forall ops env0 env c lps np ni s prop large cv nf cvTa cv' sorts,
  checkSumCtor ops env0 env c lps np ni s prop large cv nf cvTa=ret(cv',sorts)->
  InductiveBlocks.stripPis np(cv_type cv)=Some(FormerCheckFacts.parameters np cv,parameterBody np cv).
Proof.
  intros ops env0 env c lps np ni s prop large cv nf cvTa cv' sorts hc.
  destruct(ConstructorCheckFacts.checkSumCtor_return ops env0 env c lps np ni s prop large cv nf cvTa cv' sorts hc)
    as[he[hcheck[bs[body[ps[ptail[tps[ttail[fvs[rest[hs more]]]]]]]]]]].
  unfold FormerCheckFacts.parameters,parameterBody;apply stripPis_prefix.
  rewrite(stripPis_piBinders(np+nf)(cv_type cv)bs body hs),length_app.
  pose proof(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hs));lia.
Qed.
Theorem checkSumCtors_items:forall ops env0 env c lps np ni s prop large cvTa cs out sorts,
  checkSumCtors ops env0 env c lps np ni s prop large cvTa cs=ret(out,sorts)->
  out=cs /\ forall j cv nf,nth_error cs j=Some(cv,nf)->exists us,
    nth_error sorts j=Some us /\ checkSumCtor ops env0 env c lps np ni s prop large cv nf cvTa=ret(cv,us).
Proof.
  intros ops env0 env c lps np ni s prop large cvTa cs;induction cs as[|[cv nf]cs ih];intros out sorts hc;cbn[checkSumCtors]in hc.
  - inversion hc;subst;split;[reflexivity|intros[|j]cv nf hi;discriminate].
  - apply bind_ok in hc as[[cv' us][hcv hc]];apply bind_ok in hc as[[rest uss][hcs hc]].
    pose proof(checkSumCtor_stored ops env0 env c lps np ni s prop large cv nf cvTa cv' us hcv)as he;subst cv'.
    inversion hc;subst out sorts;destruct(ih rest uss hcs)as[hr hi];subst rest;split;[reflexivity|].
    intros[|j]c0 f0 hj;cbn[nth_error]in hj|-*.
    + inversion hj;subst;exists us;auto.
    + exact(hi j c0 f0 hj).
Qed.
Theorem checkBlockCtors_items:forall ops env0 env p members css sortss,
  checkBlockCtors ops env0 env p members=ret(css,sortss)->
  css=map(fun a=>InductiveBlocks.ms_ctors(fst a))members /\
  forall m ms cvTa,nth_error members m=Some(ms,cvTa)->exists sorts,
    nth_error sortss m=Some sorts /\
    checkSumCtors ops env0 env(cv_name(InductiveBlocks.ms_cvT ms))(InductiveBlocks.blockLps p)
      (InductiveBlocks.bs_nP p)(InductiveBlocks.ms_nIdx ms)(InductiveBlocks.bs_resSort p)
      (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)cvTa(InductiveBlocks.ms_ctors ms)=ret(InductiveBlocks.ms_ctors ms,sorts).
Proof.
  intros ops env0 env p members;induction members as[|[ms cv]members ih];intros css sortss hc;cbn[checkBlockCtors]in hc.
  - inversion hc;subst;split;[reflexivity|intros[|m]ms cv hi;discriminate].
  - apply bind_ok in hc as[[cs sorts][hcs hc]];apply bind_ok in hc as[[css' sortss'][hrest hc]].
    destruct(checkSumCtors_stored _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcs)as[he hl];subst cs.
    inversion hc;subst css sortss;destruct(ih css' sortss' hrest)as[he hi];subst css';split;[reflexivity|].
    intros[|m]m0 c0 hm;cbn[nth_error]in hm|-*.
    + inversion hm;subst;exists sorts;auto.
    + exact(hi m m0 c0 hm).
Qed.
End ConstructorGroupFacts.
Print Assumptions ConstructorGroupFacts.checkBlockCtors_items.
