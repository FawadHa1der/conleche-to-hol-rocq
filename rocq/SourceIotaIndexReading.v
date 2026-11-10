(** The source case-three index gate compares the exact residual result
    indices. At zero indices its shortcut is justified by the accepted
    telescope lengths. Combining the checked parameters and universes gives
    definitional equality of the two former applications, including Prop. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall LevelCompare
  SourceClaims SourceQuick SourceDefEq IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIotaIndexReading.
Import BlockInstallation.
Theorem comparisons:forall ops env d mi rp np T args idx residual,
  IotaExecution.piResidual T args=Some residual->
  length idx=mi-rp->length(skipn np(getAppArgs residual))=mi-rp->
  IotaExecution.iotaIndexOk ops env d mi rp np T args idx=ret true->
  Forall2(fun a b=>opDefEq ops env d a b=ret true)(skipn np(getAppArgs residual))idx.
Proof.
  intros ops env d mi rp np T args idx residual hr hi hj hc.
  unfold IotaExecution.iotaIndexOk in hc;destruct(mi=?rp)eqn:he.
  - apply Nat.eqb_eq in he;subst mi;rewrite Nat.sub_diag in hi,hj.
    apply length_zero_iff_nil in hi,hj;rewrite hi,hj;constructor.
  - rewrite hr in hc;exact(IotaExecution.defEqList_success _ _ _ _ _ hc).
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Hypothesis equal:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem result:forall d mi rp np T args idx residual name sourceUs targetUs params,
  IotaExecution.piResidual T args=Some residual->
  getAppFn residual=EConst name sourceUs->
  UniverseCompare.isEquivList sourceUs targetUs=Some true->
  IotaExecution.defEqList ops env d(firstn np(getAppArgs residual))params=ret true->
  length idx=mi-rp->length(skipn np(getAppArgs residual))=mi-rp->
  IotaExecution.iotaIndexOk ops env d mi rp np T args idx=ret true->
  SourceClaims.DefEq env model phi d residual(mkAppN(EConst name targetUs)(params++idx)).
Proof.
  intros d mi rp np T args idx residual name sourceUs targetUs params hr hh hu hp hi hj hc.
  pose proof(IotaExecution.defEqList_success _ _ _ _ _ hp)as hparams.
  pose proof(comparisons ops env d mi rp np T args idx residual hr hi hj hc)as hindices.
  assert(hconvert:forall xs ys,Forall2(fun a b=>opDefEq ops env d a b=ret true)xs ys->
    Forall2(SourceClaims.DefEq env model phi d)xs ys).
  { intros xs ys hh';induction hh';[constructor|constructor;[apply equal;exact H|exact IHhh']]. }
  assert(hargs:Forall2(SourceClaims.DefEq env model phi d)(getAppArgs residual)(params++idx)).
  { rewrite <-(firstn_skipn np(getAppArgs residual));apply Forall2_app.
    - apply hconvert;exact hparams.
    - apply hconvert;exact hindices. }
  rewrite <-(mkAppN_getApp residual)at 1;rewrite hh.
  apply(SourceQuick.applications env model phi d _ _ _ _ hargs).
  exact(SourceDefEq.constant env model phi d name sourceUs targetUs hu).
Qed.
End Reading.
End SourceIotaIndexReading.
Print Assumptions SourceIotaIndexReading.result.
