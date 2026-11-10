(** Stored eta flags record successful constructor/former lookups and the
    exact eta-constructor equality. The construction applies equally to
    ordinary and auxiliary nested rules; it does not depend on flat models. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor IotaExecution SourceResolveMajor.
Import ListNotations.
Unset Implicit Arguments.
Module StoredEtaLinks.
Import BlockInstallation BlockRecursors.
Lemma pi_result:forall e,BlockRecursors.piResult e=IotaExecution.piResult e.
Proof.
  induction e;try reflexivity;unfold BlockRecursors.piResult in *;cbn[InductiveBlocks.piBinders IotaExecution.piResult].
  destruct(InductiveBlocks.piBinders e2);cbn[snd]in *;exact IHe2.
Qed.
Lemma sum_flags:forall find np cs rhss,
  Forall(fun rule=>rr_eta rule=recRuleEtaOf find(rr_ctor rule))(sumRules find np cs rhss).
Proof.
  intros find np cs;induction cs as[|[cv nf]cs ih];intros[|rhs rhss];cbn[sumRules];constructor;[reflexivity|apply ih].
Qed.
Theorem flags:forall find cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_eta rule=recRuleEtaOf find(rr_ctor rule).
Proof.
  intros find cv rp major rhss rule hr;unfold tgtStoredRules in hr;destruct(majorMember major).
  - exact(proj1(Forall_forall _ _)(sum_flags find(majorNumParams major)(majorCtors major)rhss)rule hr).
  - apply in_map_iff in hr as[old[he hi]];subst rule;cbn[rr_eta rr_ctor].
    exact(proj1(Forall_forall _ _)(sum_flags find(majorNumParams major)(majorCtors major)rhss)old hi).
Qed.
Theorem checked:forall find cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_eta rule=true->
  exists ctor np nf name us former caps,
    find(rr_ctor rule)=Some(CICtor ctor np nf) /\
    getAppFn(IotaExecution.piResult(cv_type ctor))=EConst name us /\
    find name=Some(CIInd former caps) /\caps_eta caps=true /\caps_etaCtor caps=rr_ctor rule.
Proof.
  intros find cv rp major rhss rule hr heta;rewrite(flags _ _ _ _ _ _ hr)in heta.
  unfold recRuleEtaOf in heta;destruct(find(rr_ctor rule))as[ci|]eqn:hc;[destruct ci as[a|a v h|a|a cp|ctor np nf|a mi pre rs]|];try discriminate.
  rewrite pi_result in heta.
  destruct(getAppFn(IotaExecution.piResult(cv_type ctor)))as[i|i ty|l|name us|f a|A b|A b|A v b|lit|sn i e]eqn:hh;try discriminate.
  destruct(find name)as[ci|]eqn:hf;[destruct ci as[a|a v h|a|former caps|a np' nf'|a mi pre rs]|];try discriminate.
  repeat rewrite andb_true_iff in heta;destruct heta as[[he hn]hl];apply Name_eqb_eq in hn.
  exists ctor,np,nf,name,us,former,caps;repeat split;try assumption;reflexivity.
Qed.
Section Retained.
Variables(find:Name->option ConstantInfo)(env:Env).
Hypothesis keep:forall n ci,find n=Some ci->Env_find env n=Some ci.
Theorem constructor:forall cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_eta rule=true->
  exists ctor np nf,Env_find env(rr_ctor rule)=Some(CICtor ctor np nf).
Proof.
  intros cv rp major rhss rule hr he;destruct(checked _ _ _ _ _ _ hr he)as[ctor[np[nf[name[us[former[caps[hc rest]]]]]]]].
  exists ctor,np,nf;exact(keep _ _ hc).
Qed.
Theorem constructors:forall cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_eta rule=true->resolved env(rr_ctor rule)=true.
Proof.
  intros cv rp major rhss rule hr he;destruct(checked _ _ _ _ _ _ hr he)as[ctor[np[nf[name[us[former[caps[hc rest]]]]]]]].
  unfold resolved;rewrite(keep _ _ hc);reflexivity.
Qed.
Theorem heads:forall cv rp major rhss,SourceResolveMajor.Heads env(tgtStoredRules find cv rp major rhss).
Proof.
  intros cv rp major rhss rule hr he ctor np nf name us former caps hc hh hf.
  destruct(checked _ _ _ _ _ _ hr he)as[ctor0[np0[nf0[name0[us0[former0[caps0[hc0[hh0[hf0[heta hname]]]]]]]]]]].
  pose proof(keep _ _ hc0)as hc1;rewrite hc in hc1;inversion hc1;subst ctor0 np0 nf0.
  rewrite hh in hh0;inversion hh0;subst name0 us0.
  pose proof(keep _ _ hf0)as hf1;rewrite hf in hf1;inversion hf1;subst former0 caps0.
  rewrite hname;unfold resolved;rewrite hc;reflexivity.
Qed.
End Retained.
End StoredEtaLinks.
Print Assumptions StoredEtaLinks.heads.
