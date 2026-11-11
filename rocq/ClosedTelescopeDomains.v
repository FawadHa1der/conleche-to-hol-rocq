(** Recover the exact de Bruijn domains of a generated closed telescope.
    Both the source's closed field inputs and its checked no-free-variable
    result are used, so abstraction cannot silently capture an old bvar. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenTyping FlatTeleAcc
  U4Slots GeneratedPrefixClosed FlatConstructorInstall FieldInvariants AcceptedParameterFit.
Import ListNotations.
Unset Implicit Arguments.
Module ClosedTelescopeDomains.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma body_range:forall fs dep body,fvarRange(closeTelescope fs dep body)<=dep->fvarRange body<=dep+length fs.
Proof.
  induction fs;intros dep body bounded;cbn[length closeTelescope]in *;[lia|].
  cbn[closeTelescope fvarRange]in bounded.
  pose proof(IHfs(S dep)body(GeneratedPrefixClosed.abstract_range_inv(closeTelescope fs(S dep)body)dep 0 ltac:(lia)));lia.
Qed.
Theorem rebuilt:forall fs body,Forall GeneratedPrefixClosed.Closed fs->
  hasFvar(closeTelescope fs 0 body)=false->
  closeTelescope fs 0 body=InductiveBlocks.mkPis(FlatTelescopeAccessibility.readFields 0 fs)(readAt(length fs)body).
Proof.
  intros fs body closed nofree.
  pose proof(FlatConstructorInstallation.hasFvar_range _ nofree)as range.
  pose proof(ConstructorU4Slots.closeN_telescope fs 0 body
    (GeneratedPrefixClosed.telescope_scope fs 0 body closed ltac:(lia))
    (body_range fs 0 body ltac:(lia)))as rebuilt.
  unfold readAt at 1 in rebuilt;rewrite closeN_of_no_fvar in rebuilt by exact nofree;exact rebuilt.
Qed.
Theorem stripped:forall fs body,Forall GeneratedPrefixClosed.Closed fs->
  hasFvar(closeTelescope fs 0 body)=false->
  InductiveBlocks.stripPis(length fs)(closeTelescope fs 0 body)=
    Some(FlatTelescopeAccessibility.readFields 0 fs,readAt(length fs)body).
Proof.
  intros fs body closed nofree;rewrite(rebuilt fs body closed nofree).
  rewrite <-(ConstructorFieldInvariants.readFields_length fs 0)at 1;apply AcceptedParameterFit.strip_mkPis.
Qed.
End ClosedTelescopeDomains.
Print Assumptions ClosedTelescopeDomains.stripped.
