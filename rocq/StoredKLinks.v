(** K flags on generated rules come from actual stored constructor/former
    metadata. For newly constructed block capabilities they identify a
    single nullary constructor in a single Prop member. This supplies the
    syntactic side of the proof-valued nullary graph decoder. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor IotaExecution StoredEtaLinks.
Import ListNotations.
Unset Implicit Arguments.
Module StoredKLinks.
Import BlockInstallation BlockPositivity BlockRecursors.
Module B:=InductiveBlocks.
Lemma sum_flags:forall find np cs rhss,
  Forall(fun rule=>rr_k rule=recRuleKOf find(rr_ctor rule))(sumRules find np cs rhss).
Proof.
  intros find np cs;induction cs as[|[cv nf]cs ih];intros[|rhs rhss];cbn[sumRules];constructor;[reflexivity|apply ih].
Qed.
Theorem flags:forall find cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_k rule=recRuleKOf find(rr_ctor rule).
Proof.
  intros find cv rp major rhss rule hr;unfold tgtStoredRules in hr;destruct(majorMember major).
  - exact(proj1(Forall_forall _ _)(sum_flags find(majorNumParams major)(majorCtors major)rhss)rule hr).
  - apply in_map_iff in hr as[old[he hi]];subst rule;cbn[rr_k rr_ctor].
    exact(proj1(Forall_forall _ _)(sum_flags find(majorNumParams major)(majorCtors major)rhss)old hi).
Qed.
Theorem checked:forall find cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_k rule=true->
  exists ctor np name us former caps,
    find(rr_ctor rule)=Some(CICtor ctor np 0) /\
    getAppFn(IotaExecution.piResult(cv_type ctor))=EConst name us /\
    find name=Some(CIInd former caps) /\caps_ruleK caps=true.
Proof.
  intros find cv rp major rhss rule hr hk;rewrite(flags _ _ _ _ _ _ hr)in hk.
  unfold recRuleKOf in hk;destruct(find(rr_ctor rule))as[ci|]eqn:hc;
    [destruct ci as[a|a v h|a|a cp|ctor np nf|a mi pre rs]|];try discriminate.
  rewrite StoredEtaLinks.pi_result in hk.
  destruct(getAppFn(IotaExecution.piResult(cv_type ctor)))as[i|i ty|l|name us|f a|A b|A b|A v b|lit|sn i e]eqn:hh;try discriminate.
  destruct(find name)as[ci|]eqn:hf;[destruct ci as[a|a v h|a|former caps|a np' nf'|a mi pre rs]|];try discriminate.
  apply andb_true_iff in hk as[hk hz];apply Nat.eqb_eq in hz;subst nf.
  exists ctor,np,name,us,former,caps;repeat split;assumption.
Qed.
Theorem block_caps:forall p m recursive,caps_ruleK(B.blockCapsAt p m recursive)=true->
  B.blockK p=1 /\B.bs_isProp p=true /\exists cv,B.ms_ctors(nth m(B.bs_members p)B.defaultMember)=[(cv,0)].
Proof.
  intros p m recursive;unfold B.blockCapsAt.
  destruct(B.ms_ctors(nth m(B.bs_members p)B.defaultMember))as[|[cv nf][|other cs]]eqn:hc;
    cbn[caps_ruleK snd];intro hk;try discriminate.
  repeat rewrite andb_true_iff in hk;destruct hk as[[hw hn]hp].
  apply Nat.eqb_eq in hw,hn;subst nf;split;[exact hw|split;[exact hp|exists cv;reflexivity]].
Qed.
End StoredKLinks.
Print Assumptions StoredKLinks.checked.
Print Assumptions StoredKLinks.block_caps.
