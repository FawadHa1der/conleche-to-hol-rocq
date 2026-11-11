(** The stored eta flag includes the constructor/former universe-name
    agreement used by actual eta fabrication. These are direct facts of
    tgtStoredRules and remain valid when its successful lookups survive. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockRecursor IotaExecution StoredEtaLinks SourceNullaryEta.
Unset Implicit Arguments.
Module StoredEtaSignature.
Import BlockInstallation BlockRecursors.
Theorem compatible:forall find cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_eta rule=true->
  forall ctor np nf T us former caps,
  find(rr_ctor rule)=Some(CICtor ctor np nf)->
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst T us->
  find T=Some(CIInd former caps)->
  caps_eta caps=true /\caps_etaCtor caps=rr_ctor rule /\cv_lparams ctor=cv_lparams former.
Proof.
  intros find cv rp major rhss rule hr he ctor np nf T us former caps hc hh hf.
  rewrite(StoredEtaLinks.flags _ _ _ _ _ _ hr)in he;unfold recRuleEtaOf in he.
  rewrite hc,StoredEtaLinks.pi_result,hh,hf in he.
  repeat rewrite andb_true_iff in he;destruct he as[[heta hname]hlevels].
  split;[exact heta|split;[apply Name_eqb_eq;exact hname|apply SourceNullaryEta.names_equal;exact hlevels]].
Qed.
End StoredEtaSignature.
Print Assumptions StoredEtaSignature.compatible.
