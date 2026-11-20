(** Actual indexed definition unfolding with full lazy-value diagnostics.
    Universe arity is checked before querying the memo. Theorems and opaque
    declarations do not unfold; rebuilding the spine changes no cache. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex CachedCoreCalls CachedPrimitiveSyntax
 SourceDiagnosticState SourceDiagnosticStored.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticUnfold.
Module S:=SourceDiagnosticState.
Definition unfoldDefinition fe e:S.CheckCM(option Expr):=match getAppFn e with
 |EConst n us=>match SourceIndex.find fe n with
 |Some(CIDefn cv _ _)=>if List.length us=?List.length(cv_lparams cv)then
 S.bind(SourceDiagnosticStored.values fe n us)(fun value=>S.ret(Some(mkAppN value(getAppArgs e))))
 else S.ret None|_=>S.ret None end|_=>S.ret None end.
Theorem refines fe e:S.Refines(unfoldDefinition fe e)(CachedCoreCalls.unfoldDefinitionI fe e).
Proof.
 unfold unfoldDefinition,CachedCoreCalls.unfoldDefinitionI;destruct(getAppFn e);try apply S.ret_refines.
 destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try apply S.ret_refines.
 destruct(List.length l=?List.length(cv_lparams val));[|apply S.ret_refines].
 apply S.bind_refines;[apply SourceDiagnosticStored.values_refine|intro unfolded;intro s;reflexivity].
Qed.
End SourceDiagnosticUnfold.
Print Assumptions SourceDiagnosticUnfold.refines.
