(** Exact successful execution through string-name capacity checks and
    four-word record positioning. The room check uses the original multiplication expression. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaStringPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaStringPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushHead.
Definition stringPushHeadState s c g := setLoc (setLoc (setLoc s 6 c) 7 (mul c (W 4))) 9 g.
Local Opaque U W.
Theorem string_push_head p k tail s r t : step p k (stringPushHead tail) s=Ok (r,t) ->
  exists c g,
    getZ (words (heap s) (tier0 1)) (U (add (W 36) (locals s 0)))=Some c /\
    getZ (words (heap s) (tierA 36 (locals s 0))) (U (W 0))=Some g /\
    (U (W 67108864)<=?U c)=false /\
    (U (len64 (heap s) (tierA 35 (locals s 0)))<?U (mul (add c (W 1)) (W 4)))=false /\
    step p k tail (stringPushHeadState s c g)=Ok (r,t).
Proof.
  unfold stringPushHead; cbn [step evalE bind evalBin]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (add (W 36) (locals s 0)))) as [c|] eqn:Count;
    cbn [bind setLoc heap locals Nat.eqb evalC evalCmp evalE step]; [|discriminate].
  destruct (U (W 67108864)<=?U c) eqn:Cap; cbn [bind step evalE evalC evalCmp setLoc heap locals Nat.eqb]; [discriminate|].
  cbn [evalBin].
  destruct (U (len64 (heap s) (tierA 35 (locals s 0)))<?U (mul (add c (W 1)) (W 4))) eqn:Room;
    cbn [bind step evalE setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (getZ (words (heap s) (tierA 36 (locals s 0))) (U (W 0))) as [g|] eqn:Header;
    cbn [bind]; [|discriminate].
  intro Run; exists c,g; repeat split; try assumption; reflexivity.
Qed.
Print Assumptions string_push_head.
End AguaLArenaStringPushHead.
