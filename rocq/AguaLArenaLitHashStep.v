(** One actual checked lit_hash load and FNV step preserves the finite
    tagged-pool hash computation and the resolved-slice invariant. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolHash AguaLArenaStringReadCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolHash AguaLArenaStringReadCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLitHashStep.
Definition HashResolved s := locals s 4=poolTier (locals s 0) /\ locals s 5=poolIndex (locals s 0) /\
  U (poolIndex (locals s 0))+U (locals s 1)<=1099511627776.
Definition hashAt s := poolHashFrom (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3).
Definition hashAdvance s := setLoc
  (setLoc s 3 (poolHashStep (locals s 3) (poolRead (heap s) (add (locals s 0) (locals s 2)))))
  2 (add (locals s 2) (W 1)).
Local Opaque U W.
Theorem lit_hash_body p k s r final : HashResolved s -> U (locals s 2)<U (locals s 1) ->
  step p k litHashBody s=Ok (r,final) -> r=Normal /\ final=hashAdvance s.
Proof.
  intros [T [X Bound]] Less; unfold litHashBody; cbn [step evalE evalBin bind]; fold add mul; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA 0 (locals s 4))) (U (add (locals s 5) (locals s 2)))) as [v|] eqn:Read;
    cbn [bind]; [|discriminate].
  intro Run; injection Run as Signal State; subst r final; split; [reflexivity|].
  unfold hashAdvance,poolHashStep; rewrite pool_read_resolved by lia; rewrite <-T,<-X.
  unfold readWord,getD; rewrite Read; reflexivity.
Qed.
Theorem hash_advance_resolved s : HashResolved s -> HashResolved (hashAdvance s).
Proof. exact (fun H=>H). Qed.
Theorem hash_advance_model s : U (locals s 2)<U (locals s 1) -> hashAt s=hashAt (hashAdvance s).
Proof. intro Less; unfold hashAt; apply pool_hash_next; exact Less. Qed.
Print Assumptions lit_hash_body.
End AguaLArenaLitHashStep.
