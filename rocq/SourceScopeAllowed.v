(** Exact scopeAllowed success supplies the framed annotation-leaf subset
    needed by source fabrication reductions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SyntaxEquality CoreLiterals BlockInstall MajorPreparation SourceFrame.
Unset Implicit Arguments.
Module SourceScopeAllowed.
Import CoreLiterals BlockInstallation MajorPreparation SourceFrame.
Lemma leaf : forall x y, leafEq x y=true -> x=y.
Proof.
  intros [i A][j B]h;unfold leafEq in h;cbn in h;apply andb_true_iff in h as[hi ht].
  apply Nat.eqb_eq in hi;apply eqExpr_true in ht;subst;reflexivity.
Qed.
Theorem frame : forall d fab major, scopeAllowed d fab major=true -> Frame d major ->
  Frame d fab /\ LeavesSub fab major.
Proof.
  intros d fab major h [hw[hb hl]];unfold scopeAllowed in h.
  repeat rewrite andb_true_iff in h;destruct h as[[hfw hfb]hsub].
  assert(hs:LeavesSub fab major).
  { intros x hx;apply forallb_forall with(x:=x)in hsub;[|exact hx].
    apply existsb_exists in hsub as[y[hy he]];apply leaf in he;subst;exact hy. }
  split;[split;[exact hfw|split]|exact hs].
  - apply bounded_spec in hfb;lia.
  - eapply leaves_bounded_sub;eauto.
Qed.
End SourceScopeAllowed.
Print Assumptions SourceScopeAllowed.frame.
