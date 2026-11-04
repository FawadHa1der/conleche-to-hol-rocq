(** Exact three-way decomposition of emitted Call code. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Parse AguaL AguaLCompileContext AguaLCompileStmt AguaLCallArguments AguaLCallFuel AguaLCallResults.
Import ListNotations X64 X64Parse AguaLCompileContext AguaLCompileStmt AguaLCallArguments AguaLCallFuel AguaLCallResults.
Module AguaLCallCode.
Lemma call_code c path xs f args : compileS c path (AguaL.Call xs f args)=
  callPrefix c args++([Instruction (Call (functionLabel f))]++transferResults c xs (functionResults c f)).
Proof. rewrite compile_call_factor; unfold callPrefix,transferResults; rewrite !app_assoc; reflexivity. Qed.
End AguaLCallCode.
