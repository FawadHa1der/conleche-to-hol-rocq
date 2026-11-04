(** Every concrete little-endian load fits its byte width. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory.
Import X64Words X64 X64Memory.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64LoadRange.
Theorem load_range n m a value : load n m a=Some value -> 0<=value<bytesModulus n.
Proof.
  revert a value; induction n as [|n IH]; intros a value Read.
  - inversion Read; cbn [bytesModulus]; lia.
  - change (match m a,load n m (add a (W 1)) with Some b,Some v=>Some (UB b+256*v)|_,_=>None end=Some value) in Read.
    destruct (m a) as [b|]; [|discriminate]; destruct (load n m (add a (W 1))) as [v|] eqn:Rest; [|discriminate].
    inversion Read; subst value; pose proof (IH _ _ Rest); pose proof (UB_range b); change (0<=UB b+256*v<256*bytesModulus n); lia.
Qed.
Theorem load_word_range m a value : load 8 m a=Some value -> U (W value)=value.
Proof. intro Read; rewrite U_W,Z.mod_small; [reflexivity|exact (@load_range 8 m a value Read)]. Qed.
Print Assumptions load_word_range.
End X64LoadRange.
