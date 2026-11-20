(** Instantiate every serial driver checker operation with the actual rich
    recursive checker, immediate declaration checker and inductive builder. *)
From ConLeche Require Import Syntax CoreKnot SourceDiagnosticComplete SourceDiagnosticExecutable
 SourceDiagnosticDriver SourceSerialDeclsIO SourceIOEffects SourceIOTraceFacts.
Import SourceIOEffects SourceIOTraceFacts.
Unset Implicit Arguments.
Module SourceSerialDeclsComplete.
Local Opaque CoreKnot.checkFuel SourceDiagnosticComplete.step SourceDiagnosticExecutable.core.
Definition run mode pins:=SourceSerialDeclsIO.run
 (SourceDiagnosticComplete.step mode CoreKnot.checkFuel pins)(SourceDiagnosticExecutable.core mode).
Theorem accepted mode pins stride total t0 tParse noMark ds events env:
 Runs(run mode pins stride total t0 tParse noMark ds)events(Normal(inr env))->
 SourceDiagnosticComplete.declarations mode pins ds=inr env.
Proof. apply SourceSerialDeclsIO.accepted. Qed.
Theorem no_exit mode pins stride total t0 tParse noMark ds:
 NoExit(run mode pins stride total t0 tParse noMark ds).
Proof. apply SourceSerialDeclsIO.no_exit. Qed.
End SourceSerialDeclsComplete.
Print Assumptions SourceSerialDeclsComplete.accepted.
Print Assumptions SourceSerialDeclsComplete.no_exit.
