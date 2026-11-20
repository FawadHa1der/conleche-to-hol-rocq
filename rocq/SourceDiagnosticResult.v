(** Full source diagnostic text accompanies the existing checked guard tag.
    Erasure preserves the executable result. The tag is proof-side data;
    the public source error is the original three-constructor CheckError. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import BlockInstall SourceCheckError.
Unset Implicit Arguments.
Module SourceDiagnosticResult.
Record Error:=mkError{tag:BlockInstallation.BlockError;message:list nat}.
Definition Result A:=(Error+A)%type.
Definition ret{A}(value:A):Result A:=inr value.
Definition bind{A B}(r:Result A)(f:A->Result B):Result B:=match r with inl e=>inl e|inr v=>f v end.
Definition fail{A}kind site text:Result A:=inl(mkError(BlockInstallation.mkBlockError kind site)text).
Definition guard(test:bool)kind site text:Result unit:=if test then ret tt else fail kind site text.
Definition source error:=match BlockInstallation.errorKind(tag error)with
 |BlockInstallation.Invalid=>SourceCheckError.Invalid(message error)
 |BlockInstallation.Internal=>SourceCheckError.Internal(message error)
 |BlockInstallation.Unsupported|BlockInstallation.Exhausted=>SourceCheckError.NotImplemented(message error)end.
Definition erase{A}(r:Result A):BlockInstallation.Result A:=match r with inl e=>inl(tag e)|inr v=>inr v end.
Theorem erase_bind A B(r:Result A)(f:A->Result B):erase(bind r f)=BlockInstallation.bind(erase r)(fun v=>erase(f v)).
Proof. destruct r;reflexivity. Qed.
Theorem erase_guard test kind site text:erase(guard test kind site text)=BlockInstallation.guard test kind site.
Proof. destruct test;reflexivity. Qed.
Theorem public_code error:SourceCheckError.exitCode(source error)=SourceCheckError.blockExit(tag error).
Proof. destruct error as[[kind site]text];destruct kind;reflexivity. Qed.
Theorem accepted A(r:Result A)value:erase r=inr value<->r=inr value.
Proof. destruct r;split;intro Equal;try discriminate;inversion Equal;reflexivity. Qed.
End SourceDiagnosticResult.
Print Assumptions SourceDiagnosticResult.public_code.
Print Assumptions SourceDiagnosticResult.accepted.
