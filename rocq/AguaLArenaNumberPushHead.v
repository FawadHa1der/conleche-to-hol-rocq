(** Exact successful execution through numeric-name capacity checks and
    two-word record positioning. No bound is imposed on either key word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNumberPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNumberPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushHead.
Definition numberPushHeadState s c g := setLoc (setLoc (setLoc s 4 c) 5 (mul c (W 2))) 7 g.
Local Opaque U W.
Theorem number_push_head p k tail s r t : step p k (numberPushHead tail) s=Ok (r,t) ->
  exists c g,
    getZ (words (heap s) (tier0 1)) (U (add (W 38) (locals s 0)))=Some c /\
    getZ (words (heap s) (tierA 38 (locals s 0))) (U (W 0))=Some g /\
    (U (W 67108864)<=?U c)=false /\
    (U (evalBin BShr (len64 (heap s) (tierA 37 (locals s 0))) (W 1))<=?U c)=false /\
    step p k tail (numberPushHeadState s c g)=Ok (r,t).
Proof.
  unfold numberPushHead; cbn [step evalE bind evalBin]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (add (W 38) (locals s 0)))) as [c|] eqn:Count;
    cbn [bind setLoc heap locals Nat.eqb evalC evalCmp evalE step]; [|discriminate].
  destruct (U (W 67108864)<=?U c) eqn:Cap; cbn [bind step evalE evalC evalCmp setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (U (evalBin BShr (len64 (heap s) (tierA 37 (locals s 0))) (W 1))<=?U c) eqn:Room;
    cbn [bind step evalE setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (getZ (words (heap s) (tierA 38 (locals s 0))) (U (W 0))) as [g|] eqn:Header;
    cbn [bind]; [|discriminate].
  intro Run; exists c,g; repeat split; try assumption; reflexivity.
Qed.
Print Assumptions number_push_head.
End AguaLArenaNumberPushHead.
