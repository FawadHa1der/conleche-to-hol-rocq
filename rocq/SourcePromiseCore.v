(** The six recursive checker entry points with deferred lookup effects.
    The pointwise relation includes the full cached state and diagnostics;
    the complete recursive knot must construct it, not assume an oracle. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax BlockInstall ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourcePromiseState.
Unset Implicit Arguments.
Module SourcePromiseCore.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticCore.
Record CoreFns:=mkCoreFns{
 whnfCore:bool->nat->Expr->S.CheckCM Expr;
 whnf:nat->Expr->S.CheckCM Expr;
 infer:nat->Expr->S.CheckCM Expr;
 defeq:nat->Expr->Expr->S.CheckCM bool;
 defeqE:nat->Expr->Expr->S.CheckCM bool;
 inferIO:nat->Expr->S.CheckCM Expr}.
Definition ensureSort r d e:S.CheckCM Level:=S.bind(whnf r d e)(fun w=>match w with
 |ESort u=>S.ret u|_=>S.lift(R.fail BlockInstallation.Invalid BlockInstallation.FormerSort(ScanTypes.bytes("expected a sort"%string)))end).
Record Related fe(r:CoreFns)(source:D.CoreFns):Prop:=mkRelated{
 related_whnfCore:forall cheap d e,S.Same fe(whnfCore r cheap d e)(D.whnfCore source cheap d e);
 related_whnf:forall d e,S.Same fe(whnf r d e)(D.whnf source d e);
 related_infer:forall d e,S.Same fe(infer r d e)(D.infer source d e);
 related_defeq:forall d a b,S.Same fe(defeq r d a b)(D.defeq source d a b);
 related_defeqE:forall d a b,S.Same fe(defeqE r d a b)(D.defeqE source d a b);
 related_inferIO:forall d e,S.Same fe(inferIO r d e)(D.inferIO source d e)}.
Theorem sort_same fe r source d e:Related fe r source->S.Same fe(ensureSort r d e)(D.ensureSort source d e).
Proof.
 intro Same;unfold ensureSort,D.ensureSort;apply S.bind_same;[exact(related_whnf fe r source Same d e)|].
 intro w;destruct w;first[apply S.lift_same|apply S.ret_same].
Qed.
End SourcePromiseCore.
Print Assumptions SourcePromiseCore.sort_same.
