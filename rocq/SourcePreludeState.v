(** A concrete finite verified replay of the exact parsed prelude.
    The executed flat/own trace is checked independently of acceptance;
    these facts will construct its model from the empty environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall CoreKnot SourceCheckDecl SourceFlatScope SourcePreludeParse.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreludeState.
Import BlockInstallation.
Definition fuel:=256.
Definition ops:=CoreKnot.opsAt ModeVerified fuel.
(* Lazy reduction only unfolds the demanded prefix of the source's 2^62
   inner-loop budgets; eager VM evaluation would materialize their unary
   representations before running the first checker call. *)
Definition checked:=Eval lazy in
  SourceCheckDecl.checkDeclsPure ModeVerified ops[]SourcePreludeParse.declarations.
Definition environment:=match checked with inr env=>env|inl _=>Env_empty end.
Theorem accepted:SourceCheckDecl.checkDeclsPure ModeVerified ops[]SourcePreludeParse.declarations=ret environment.
Proof. lazy;reflexivity. Qed.
Theorem flat_scope:SourceFlatScope.trace ModeVerified ops[]Env_empty SourcePreludeParse.declarations=true.
Proof. lazy;reflexivity. Qed.
End SourcePreludeState.
Print Assumptions SourcePreludeState.accepted.
