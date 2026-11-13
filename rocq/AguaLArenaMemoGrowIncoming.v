(** The final probe of growth loads the original incoming key into the
    scratch key locals and follows the real checked free-slot block. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoFreeCode AguaLArenaMemoFreeState
  AguaLArenaMemoFreeBlock AguaLArenaMemoRehashModel AguaLArenaMemoGrowCode.
Import ListNotations X64Words AguaL AguaLArenaMemoFreeCode AguaLArenaMemoFreeState
  AguaLArenaMemoFreeBlock AguaLArenaMemoRehashModel AguaLArenaMemoGrowCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowIncoming.
Local Opaque U W add memoFreeBlock.
Theorem memo_grow_incoming p fuel array s r final : step p (exec p fuel) (memoGrowIncoming array) s=Ok(r,final) ->
  r=Normal /\ heap final=heap s /\
  (forall x,(x<9)%nat -> x<>4%nat -> locals final x=locals s x) /\
  memoSlotProbe array (heap s) (locals s 0) (locals s 1) (locals s 6) (locals s 7) (locals s 8)=
    [W 0;locals final 4;locals final 9].
Proof.
  intro Run;unfold memoGrowIncoming in Run;cbn [step evalE bind] in Run.
  destruct (memo_free_block p fuel array (setLoc (setLoc s 10 (locals s 0)) 11 (locals s 1)) r final Run)
    as [Signal [Memory [Fields Model]]];split;[exact Signal|split;[exact Memory|split]].
  - intros x Range X;rewrite Fields by lia;cbn [setLoc locals].
    rewrite (proj2 (Nat.eqb_neq _ _) (ltac:(lia):x<>11%nat)),(proj2 (Nat.eqb_neq _ _) (ltac:(lia):x<>10%nat));reflexivity.
  - exact Model.
Qed.
Print Assumptions memo_grow_incoming.
End AguaLArenaMemoGrowIncoming.
