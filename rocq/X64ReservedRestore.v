(** Recover the result slot and every other local, including the
    caller's return word, after the callee's ordinary return. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RomNamesHead X64RomEqFrame
  X64RomPairFrame X64RomLsRestore X64ReservedEntry AguaLPhysicalLayout
  AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalCallPush.
Import X64Words X64 X64RomNamesHead X64RomEqFrame X64RomPairFrame
  X64RomLsRestore X64ReservedEntry AguaLPhysicalLayout AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedRestore.
Local Opaque load.

Record ReservedRestored G j d u : Prop := {
  rr_space : Distance G u = 1073741712;
  rr_table : U (regs u R15) = Z.of_nat (tableAddress G);
  rr_fuel : U (regs u R14) <= U (regs d R14) - 1;
  rr_bounds : FrameBounds G u 5;
  rr_room : CallRoom G u;
  rr_fits : U (regs d RAX) < 4294967296;
  rr_local : NameSlot u j (regs d RAX);
  rr_other : forall i w, (i <= 5)%nat -> i <> j -> NameSlot d i w -> NameSlot u i w
}.

Theorem reserved_restored b G h j reload dest ret d s u :
  (j < 5)%nat -> LayoutOk G -> StackSize G -> ReservedEntry b G h j reload dest ret d s ->
  TPost G 0 (machine s) u -> ReservedRestored G j d u.
Proof.
  intros J Layout Size Entry Post.
  assert (Space : Distance G u = 1073741712).
  { pose proof (re_space _ _ _ _ _ _ _ _ _ Entry) as Dist.
    unfold Distance in Dist |- *. rewrite (restored_top _ _ _ Post). lia. }
  destruct (post_bounds G u Size Space) as [Bounds Room].
  constructor.
  - exact Space.
  - rewrite (tp_table Post). exact (re_table _ _ _ _ _ _ _ _ _ Entry).
  - rewrite <- (re_fuel _ _ _ _ _ _ _ _ _ Entry). exact (tp_fuel Post).
  - exact Bounds.
  - exact Room.
  - exact (re_fits _ _ _ _ _ _ _ _ _ Entry).
  - exact (reserved_slot G (machine s) u j (regs d RAX) Layout Bounds Post ltac:(lia)
      (re_local _ _ _ _ _ _ _ _ _ Entry)).
  - intros i w I Diff Old.
    exact (reserved_slot G (machine s) u i w Layout Bounds Post I
      (re_other _ _ _ _ _ _ _ _ _ Entry i w I Diff Old)).
Qed.

End X64ReservedRestore.
