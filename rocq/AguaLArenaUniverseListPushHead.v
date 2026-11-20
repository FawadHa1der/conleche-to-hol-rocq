(** Exact successful execution through universe-list capacity checks and
    three-word record positioning. The room check uses the original multiplication expression. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaUniverseListPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaUniverseListPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushHead.
Definition universeListPushHeadState s c g := setLoc (setLoc (setLoc s 5 c) 6 (mul c (W 3))) 15 g.
Local Opaque U W.
Theorem universe_list_push_head p k tail s r t : step p k (universeListPushHead tail) s=Ok (r,t) ->
  exists c g,
    getZ (words (heap s) (tier0 1)) (U (add (W 40) (locals s 0)))=Some c /\
    getZ (words (heap s) (tierA 40 (locals s 0))) (U (W 0))=Some g /\
    (U (W 67108864)<=?U c)=false /\
    (U (len64 (heap s) (tierA 39 (locals s 0)))<?U (mul (add c (W 1)) (W 3)))=false /\
    (U (len64 (heap s) (tierA 58 (locals s 0)))<=?U c)=false /\
    step p k tail (universeListPushHeadState s c g)=Ok (r,t).
Proof.
  unfold universeListPushHead; cbn [step evalE bind evalBin]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (add (W 40) (locals s 0)))) as [c|] eqn:Count;
    cbn [bind setLoc heap locals Nat.eqb evalC evalCmp evalE step]; [|discriminate].
  destruct (U (W 67108864)<=?U c) eqn:Cap; cbn [bind step evalE evalC evalCmp setLoc heap locals Nat.eqb]; [discriminate|].
  cbn [evalBin].
  destruct (U (len64 (heap s) (tierA 39 (locals s 0)))<?U (mul (add c (W 1)) (W 3))) eqn:Room;
    cbn [bind step evalE evalC evalCmp setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (U (len64 (heap s) (tierA 58 (locals s 0)))<=?U c) eqn:Column;
    cbn [bind step evalE setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (getZ (words (heap s) (tierA 40 (locals s 0))) (U (W 0))) as [g|] eqn:Header;
    cbn [bind]; [|discriminate].
  intro Run; exists c,g; repeat split; try assumption; reflexivity.
Qed.
Print Assumptions universe_list_push_head.
End AguaLArenaUniverseListPushHead.
