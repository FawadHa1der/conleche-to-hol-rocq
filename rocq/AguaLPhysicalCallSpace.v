(** Caller stack allowances survive argument/fuel execution. Unchecked
    entry space is the actual post-CALL stack distance and is independent
    of the return word written by CALL. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CallHoare AguaLCompileContext AguaLCompileFunction AguaLFunctionPrologue
  AguaLPhysicalLayout AguaLStatementPost AguaLPhysicalCallPush AguaLNoCallFunctionComplete.
Import X64Words X64 X64CallHoare AguaLCompileContext AguaLCompileFunction AguaLFunctionPrologue
  AguaLPhysicalLayout AguaLStatementPost AguaLPhysicalCallPush AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLPhysicalCallSpace.
Local Opaque callState.
Lemma call_room_post G F d u : SPost G F d u -> CallRoom G d -> CallRoom G u.
Proof. intros Post Room; unfold CallRoom in *; rewrite (sp_stack Post); exact Room. Qed.
Lemma call_unchecked_post G c stacks f fd F d u next oldnext : SPost G F d u ->
  UncheckedSpace G c stacks f fd (callState d oldnext) -> UncheckedSpace G c stacks f fd (callState u next).
Proof.
  intros Post Space Framed Unchecked; specialize (Space Framed Unchecked).
  rewrite !call_stack in *; unfold callSP in *; rewrite (sp_stack Post); exact Space.
Qed.
Print Assumptions call_unchecked_post.
End AguaLPhysicalCallSpace.
