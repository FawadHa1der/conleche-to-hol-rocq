(** A finite runtime level sharing a handle with zero is zero. This uses
    actual node functionality and does not require parameter comparison. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaLevelGraph AguaLRuntimeLevelMeaning AguaLRuntimeLevelShape.
Import X64Words AguaLArenaLevelGraph AguaLRuntimeLevelMeaning AguaLRuntimeLevelShape.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelZeroMeaning.
Theorem runtime_zero_node levels m handle:
 RuntimeLevelRead levels m handle Syntax.LZero->RuntimeLevelNode levels m handle NodeZero.
Proof. intro Read;inversion Read;assumption. Qed.
Theorem runtime_same_zero levels m handle value:
 RuntimeLevelRead levels m handle value->RuntimeLevelRead levels m handle Syntax.LZero->value=Syntax.LZero.
Proof. intros Read Zero;exact(runtime_level_read_node _ _ _ _ Read _ (runtime_zero_node _ _ _ Zero)). Qed.
Definition zeroReply value:=match value with Syntax.LZero=>W 1|_=>W 0 end.
Theorem zero_reply_correct value:zeroReply value=W 1<->value=Syntax.LZero.
Proof. destruct value;cbn[zeroReply];split;intros;try reflexivity;discriminate. Qed.
End AguaLLevelZeroMeaning.
Print Assumptions AguaLLevelZeroMeaning.runtime_same_zero.
