(** The runtime PropWhen test is justified by the exact zeroness metadata
    emitted for a block. Thus a proof-valued major with no K shortcut
    necessarily executes the source case-three certificates. Substitution
    here is the source substitution that preserves unlisted parameters. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module IotaPropWhen.
Module U:=UniverseCompare.
Module B:=InductiveBlocks.
Definition encoded z:=match z with None=>U.Never|Some ps=>U.IfAllZero ps end.
Lemma encoded_zero:forall l,encoded(B.zeronessOf l)=U.zeronessOf l.
Proof.
  induction l;cbn[B.zeronessOf U.zeronessOf];try reflexivity.
  - rewrite <-IHl1,<-IHl2;destruct(B.zeronessOf l1),(B.zeronessOf l2);reflexivity.
  - exact IHl2.
Qed.
Lemma substituted_holds:forall phi ks us pw,
  U.holds phi(U.substPW ks us pw)=U.holds(U.substFn phi ks us)pw.
Proof.
  intros phi ks us[|ps];[reflexivity|].
  unfold U.substPW,U.bindZ;rewrite U.bindGo_holds;cbn[U.holds].
  induction ps as[|p ps ih];[reflexivity|].
  cbn[forallb];rewrite U.zeronessOf_holds,ih;reflexivity.
Qed.
Theorem never_nonzero:forall caps level lps us phi,
  caps_sortZ caps=B.zeronessOf level->IotaExecution.capsNeverZero lps us caps=true->
  Level_eval(U.substFn phi lps us)level<>0.
Proof.
  intros caps level lps us phi hc hn hz.
  unfold IotaExecution.capsNeverZero in hn;rewrite hc in hn.
  change(U.isNever(U.substPW lps us(encoded(B.zeronessOf level)))=true)in hn.
  rewrite encoded_zero in hn.
  assert(hhold:U.holds phi(U.substPW lps us(U.zeronessOf level))=true).
  { rewrite substituted_holds,U.zeronessOf_holds,hz;reflexivity. }
  destruct(U.substPW lps us(U.zeronessOf level));discriminate.
Qed.
Theorem case_three:forall env rule ctor T levels former caps level us phi,
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst T levels->
  Env_find env T=Some(CIInd former caps)->caps_sortZ caps=B.zeronessOf level->
  Level_eval(U.substFn phi(cv_lparams former)us)level=0->rr_k rule=false->
  IotaExecution.iotaCase3 env rule ctor us=true.
Proof.
  intros env rule ctor T levels former caps level us phi hh hf hc hz hk.
  assert(hnever:IotaExecution.capsNeverZero(cv_lparams former)us caps=false).
  { destruct(IotaExecution.capsNeverZero(cv_lparams former)us caps)eqn:hn;[|reflexivity].
    exfalso;exact(never_nonzero caps level(cv_lparams former)us phi hc hn hz). }
  unfold IotaExecution.iotaCase3,IotaExecution.iotaCtorNeverProp;rewrite hk,hh,hf,hnever,andb_false_r;reflexivity.
Qed.
End IotaPropWhen.
Print Assumptions IotaPropWhen.case_three.
