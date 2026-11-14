(** Skipping an actual maximal plain run preserves the source closing
    scanner. Each omitted byte is proved non-control, non-quote and
    non-backslash; no scanning result is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorStringEnd
  AguaLFrontSourceCloseEquation.
Import ListNotations ScanTypes AguaLFrontSourceCloseEquation.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceCloseSkip.
Theorem source_close_skip_prefix b j prefix rest :
  skipn j b=prefix++rest ->
  Forall(fun c=>32<=c /\ c<>34 /\ c<>92)prefix ->
  ScanCursorStringEnd.strClose b j=ScanCursorStringEnd.strClose b(j+length prefix).
Proof.
  revert j;induction prefix as[|c prefix IH];intros j Suffix Clean.
  - cbn[length];rewrite Nat.add_0_r;reflexivity.
  - inversion Clean as[|? ? [Low [Quote Slash]] Tail];subst.
    cbn[app]in Suffix;destruct(ScanCursor.suffix_head b j c(prefix++rest)Suffix)as[Head Next].
    assert(Inside:j<length b).
    { pose proof(f_equal(@length nat)Suffix)as Size;rewrite length_skipn in Size;cbn[length]in Size;lia. }
    rewrite(source_close_equation b j),(proj2(Nat.ltb_lt j(length b))Inside),Head.
    rewrite(proj2(Nat.eqb_neq c 34)Quote),(proj2(Nat.eqb_neq c 92)Slash),
      (proj2(Nat.ltb_ge c 32)Low).
    rewrite(IH(S j)Next Tail);f_equal;cbn[length];lia.
Qed.
Print Assumptions source_close_skip_prefix.
End AguaLFrontSourceCloseSkip.
