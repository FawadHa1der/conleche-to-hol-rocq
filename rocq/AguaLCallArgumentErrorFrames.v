(** Exact selected Call argument-error footprint for both ABI modes.
    A failure bypasses fuel accounting and the machine CALL instruction. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import X64 X64Frames X64FullExit AguaL AguaLCompileExpr AguaLCompileContext AguaLCompileValues AguaLGenErrorContract
  AguaLArgsContract AguaLArgsErrorFrames AguaLCallArguments AguaLTightCallArguments AguaLRegisterArgsErrorFrames.
Import ListNotations X64 X64Frames X64FullExit AguaLCompileExpr AguaLCompileContext AguaLCompileValues AguaLGenErrorContract
  AguaLArgsContract AguaLArgsErrorFrames AguaLCallArguments AguaLTightCallArguments AguaLRegisterArgsErrorFrames.
Set Implicit Arguments.
Module AguaLCallArgumentErrorFrames.
Theorem call_argument_error_frame c w l d args err budget : AguaL.evalArgs args l=AguaL.Error err ->
  CallArgsPre c w l d args budget -> Analysis (genContext c) l ->
  FullExits (prepareCall c args) "ca_error"%string (callArgsRegs c) (tightCallMemory c d args) d.
Proof.
  intros Error Pre Analysis; unfold prepareCall,CallArgsPre in *; unfold tightCallMemory,callArgumentTemps.
  destruct (registerArguments args).
  - eapply register_args_error_frame; [exact Error|exact Pre|exact Analysis].
  - apply full_exits_suffix,full_exits_memory; [intros r Scratch; right; right; exact Scratch|].
    pose proof (@compileArgs_error_frame c w l args 0 budget d err Error Pre) as Exit.
    unfold argsRegion in Exit; cbn [exprContext localCount] in Exit; rewrite Nat.sub_0_r in Exit; exact Exit.
Qed.
Print Assumptions call_argument_error_frame.
End AguaLCallArgumentErrorFrames.
