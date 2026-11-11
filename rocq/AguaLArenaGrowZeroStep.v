(** Checked source execution of all eight stores, with no memory operation
    hidden behind a phase-call primitive. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaGrowZeroCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaGrowZeroCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroStep.
Local Opaque U W.
Theorem zero_stores_run p k sa offsets tail s r t :
  step p k (zeroStatements sa offsets tail) s=Ok (r,t) ->
  step p k tail (setHeap s (zeroStoresMem sa (heap s) (locals s 0) (locals s 7) offsets))=Ok (r,t).
Proof.
  revert s; induction offsets as [|n ns IH]; intros s Run.
  - destruct s; exact Run.
  - cbn [zeroStatements step] in Run; rewrite zero_address_eval in Run; cbn [evalE bind] in Run.
    destruct (bound (zeroAddressWord (locals s 7) n) (words (heap s) (tierA sa (locals s 0)))) eqn:Inside;
      cbn [bind] in Run; [|discriminate].
    specialize (IH _ Run); cbn [setHeap heap locals] in IH.
    change (step p k tail (setHeap s (zeroStoresMem sa
      (set64 (heap s) (tierA sa (locals s 0)) (zeroAddressWord (locals s 7) n) (W 0))
      (locals s 0) (locals s 7) ns))=Ok (r,t)) in IH; exact IH.
Qed.
Theorem grow_zero_step p k sa s r t : step p k (growZeroBody sa) s=Ok (r,t) ->
  r=Normal /\ t=growZeroStep sa s.
Proof.
  intro Run; apply zero_stores_run in Run; cbn [zeroAdvance step evalE evalBin bind setLoc heap locals Nat.eqb] in Run.
  injection Run as Signal State; split; [symmetry; exact Signal|symmetry; exact State].
Qed.
Print Assumptions grow_zero_step.
End AguaLArenaGrowZeroStep.
