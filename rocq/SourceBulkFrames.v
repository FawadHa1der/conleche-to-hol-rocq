(** Source bulk substitution preserves hereditary scopes and discharges all
    substituted bound variables for framed replacement lists. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts ListInstantiation BulkFold SourceFrame.
Unset Implicit Arguments.
Module SourceBulkFrames.
Import BlockInstallation BlockPositivity OpenSyntaxFacts SourceFrame.
Theorem bounded:forall vs d e k,Forall(Frame d)vs ->WScoped d e ->LeavesBounded e ->bvarBound e<=k+length vs ->
  WScoped d(ListInstantiation.instantiateList e vs k) /\LeavesBounded(ListInstantiation.instantiateList e vs k) /\
  bvarBound(ListInstantiation.instantiateList e vs k)<=k.
Proof.
  induction vs as[|v vs ih];intros d e k hs hw hl hb.
  - change(WScoped d e /\LeavesBounded e /\bvarBound e<=k);cbn[length]in hb;split;[exact hw|split;[exact hl|lia]].
  - inversion hs as[|v0 vs0 hv hvs];subst;destruct hv as[hwv[hbv hlv]].
    destruct(ih d e(S k)hvs hw hl ltac:(cbn[length]in hb;lia))as[hw'[hl' hb']];rewrite BulkFold.cons;split.
    + apply instantiate_wscoped;assumption.
    + split;[apply instantiate_bounded_leaves;assumption|apply bvarBound_instantiate1;assumption].
Qed.
Theorem frame:forall vs d e,Forall(Frame d)vs ->WScoped d e ->LeavesBounded e ->bvarBound e<=length vs ->
  Frame d(ListInstantiation.instantiateList e vs 0).
Proof.
  intros;destruct(bounded vs d e 0 H H0 H1 H2)as[hw[hl hb]];split;[exact hw|split;[lia|exact hl]].
Qed.
End SourceBulkFrames.
Print Assumptions SourceBulkFrames.frame.
