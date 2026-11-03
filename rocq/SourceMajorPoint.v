(** Checked K/And fabrication is justified by the actual hereditary
    infer-only proof-point computation, with bounded recursive premises. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockInstall MajorPreparation
  CoreReduction CoreKnot SourceFrame SourceContext SourceClaims SourceCertificates SourceReduction
  SourcePropPoint SourcePropExecution SourceScopeAllowed.
Unset Implicit Arguments.
Module SourceMajorPoint.
Import BlockInstallation CoreReduction CoreKnot SourceFrame SourceContext.
Section Points.
Context {V : Type} `{ST : SetTheory V}.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Lemma io_point : forall d e T,
  SourceClaims.IO env m phi d e T -> SourcePropPoint.PropPoint env m phi d T ->
  SourceCertificates.Point env m phi d e.
Proof.
  intros d e T hi hp gamma rho hf hc hs hg hw.
  destruct(hi hf)as[hft[hsub hsem]].
  exact(hp hft gamma rho _ (ctx_sub(em_cval m)env phi d gamma e T hsub hc)hs
    (leaves_gr_sub(em_cval m)env phi d e T rho hsub hg)(proj1(hsem gamma rho hc hs hg hw))).
Qed.
Lemma point_red : forall d e fab, SourceCertificates.Point env m phi d e ->
  MajorPreparation.scopeAllowed d fab e=true -> SourceClaims.Red env m phi d e fab.
Proof.
  intros d e fab hp ha hf;destruct(SourceScopeAllowed.frame d fab e ha hf)as[hf' hsub].
  split;[exact hf'|split;[exact hsub|]].
  intros gamma rho hc hs hg hw hn;exfalso;apply hn;exact(hp gamma rho hf hc hs hg hw).
Qed.
Variable(coreMode:CheckMode)(limit:nat).
Hypothesis io_calls:forall fuel d e T,fuel<=limit ->inferIO(pureKnot coreMode fuel)env d e=ret T ->SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls:forall fuel d e e',fuel<=limit ->whnf(pureKnot coreMode fuel)env d e=ret e' ->SourceClaims.Red env m phi d e e'.
Theorem irrel_right : forall fuel d a b,fuel<=limit ->
  MajorPreparation.proofIrrel(majorCalls(pureKnot coreMode fuel))env d a b=ret true ->
  SourceCertificates.Point env m phi d b.
Proof.
  intros fuel d a b hlim h;unfold MajorPreparation.proofIrrel in h.
  apply bind_ok in h as[ta[ha h]];apply bind_ok in h as[tta[hta h]].
  apply bind_ok in h as[sa[hsa h]];destruct sa;try discriminate.
  apply bind_ok in h as[okA[hu h]].
  apply bind_ok in h as[tb[hb h]];apply bind_ok in h as[ttb[htb h]].
  apply bind_ok in h as[sb[hsb h]];destruct sb;try discriminate.
  apply bind_ok in h as[okB[hv h]];inversion h as[hab].
  apply andb_true_iff in hab as[haTrue hbTrue];subst okA okB.
  assert(hzero:Level_eval phi l0=0).
  { unfold liftFueled in hv;destruct(UniverseCompare.isEquiv l0 LZero)as[[|]|]eqn:he;try discriminate.
    exact(UniverseCompare.isEquiv_sound l0 LZero he phi). }
  apply io_point with(T:=tb);[exact(io_calls fuel d b tb hlim hb)|].
  exact(SourcePropExecution.point env m phi coreMode limit io_calls whnf_calls fuel d tb ttb l0 hlim htb hsb hzero).
Qed.
Theorem fabrication : forall fuel mode d tmaj major fab out,
  fuel<=limit ->verifiedChecks mode=true ->
  MajorPreparation.checkedFabrication mode(majorCalls(pureKnot coreMode fuel))env d tmaj major fab=ret out ->
  SourceClaims.Red env m phi d major out.
Proof.
  intros fuel mode d tmaj major fab out hlim hm h.
  unfold MajorPreparation.checkedFabrication in h.
  destruct(MajorPreparation.scopeAllowed d fab major)eqn:ha;[|inversion h;apply SourceReduction.refl].
  apply bind_ok in h as[tfab[ht h]];apply bind_ok in h as[eq[he h]].
  destruct eq;[|inversion h;apply SourceReduction.refl].
  rewrite hm in h;apply bind_ok in h as[ok[hp h]];destruct ok;inversion h;subst out.
  - apply point_red;[exact(irrel_right fuel d fab major hlim hp)|exact ha].
  - apply SourceReduction.refl.
Qed.
End Points.
End SourceMajorPoint.
Print Assumptions SourceMajorPoint.fabrication.
