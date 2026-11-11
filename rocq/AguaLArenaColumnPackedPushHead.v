(** Successful execution through the actual checked derived-column word push header. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaColumnPackedPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaColumnPackedPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedPushHead.
Definition columnPackedPushHeadState s c g := setLoc (setLoc (setLoc s 4 c) 5 c) 12 g.
Local Opaque U W.
Theorem column_packed_push_head p k ra sa ca cap col tail s r t :
  step p k (columnPackedPushHead ra sa ca cap col tail) s=Ok (r,t) ->
  exists c g,
    getZ (words (heap s) (tier0 1)) (U (add ca (locals s 0)))=Some c /\
    getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))=Some g /\
    (U cap<=?U c)=false /\
    (U (len64 (heap s) (tierA ra (locals s 0)))<=?U c)=false /\
    (U (len64 (heap s) (tierA col (locals s 0)))<=?U c)=false /\
    step p k tail (columnPackedPushHeadState s c g)=Ok (r,t).
Proof.
  unfold columnPackedPushHead; cbn [step evalE bind evalBin]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (add ca (locals s 0)))) as [c|] eqn:Count;
    cbn [bind setLoc heap locals Nat.eqb evalC evalCmp evalE step]; [|discriminate].
  destruct (U cap<=?U c) eqn:Cap; cbn [bind step evalE evalC evalCmp setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (U (len64 (heap s) (tierA ra (locals s 0)))<=?U c) eqn:Room;
    cbn [bind step evalE setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (U (len64 (heap s) (tierA col (locals s 0)))<=?U c) eqn:ColumnRoom;
    cbn [bind step evalE setLoc heap locals Nat.eqb]; [discriminate|].
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))) as [g|] eqn:Header;
    cbn [bind]; [|discriminate].
  intro Run; exists c,g; repeat split; try assumption; reflexivity.
Qed.
Print Assumptions column_packed_push_head.
End AguaLArenaColumnPackedPushHead.
