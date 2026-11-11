(** Successful execution through the actual checked nullary push header. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNullaryPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNullaryPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushHead.
Definition pushHeadState s c g := setLoc (setLoc (setLoc s 2 c) 3 c) 5 g.
Local Opaque U W.
Theorem nullary_push_head p k ra sa ca tail s r t :
  step p k (nullaryPushHead ra sa ca tail) s=Ok (r,t) ->
  exists c g,
    getZ (words (heap s) (tier0 1)) (U (add ca (locals s 0)))=Some c /\
    getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))=Some g /\
    (U (W 67108864)<=?U c)=false /\
    (U (len64 (heap s) (tierA ra (locals s 0)))<=?U c)=false /\
    step p k tail (pushHeadState s c g)=Ok (r,t).
Proof.
  unfold nullaryPushHead; cbn [step evalE bind evalBin]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (add ca (locals s 0)))) as [c|] eqn:Count;
    cbn [bind setLoc heap locals Nat.eqb evalC evalCmp evalE step]; [|discriminate].
  destruct (U (W 67108864)<=?U c) eqn:Cap; cbn [bind step evalE evalC evalCmp setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (U (len64 (heap s) (tierA ra (locals s 0)))<=?U c) eqn:Room;
    cbn [bind step evalE setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))) as [g|] eqn:Header;
    cbn [bind]; [|discriminate].
  intro Run; exists c,g; repeat split; try assumption; reflexivity.
Qed.
Print Assumptions nullary_push_head.
End AguaLArenaNullaryPushHead.
