(** Actual EqualityBasics operations retain the diagnostic source control flow,
    full cached state and deferred recursive calls. Their slot relation
    remains a component obligation for the constructed query knot. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CoreLiteralGuards CoreDefEq
 SourceDiagnosticEqualityBasics SourcePromiseState SourcePromiseCore SourcePromiseSyntax SourcePromiseEffects SourcePromiseIotaChecks.
Import ListNotations BlockInstallation CoreLiteralGuards.
Unset Implicit Arguments.
Module SourcePromiseEqualityBasics.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseSyntax.
Module E:=SourcePromiseEffects.
Module I:=SourcePromiseIotaChecks.
Definition boolTrueShortcutI r d a:S.CheckCM bool:=S.bind(C.whnf r d a)(fun w=>S.ret(CoreDefEq.isBoolTrue w)).
Definition defeqSpineI r d a b:S.CheckCM bool:=match getAppFn a,getAppFn b with
  |EConst n us,EConst n' us'=>if Name_eqb n n'&&(length(getAppArgs a)=?length(getAppArgs b))then
    S.bind(E.levelList us us')(fun o=>match o with
      |Some true=>I.defEqListI r d(rev(getAppArgs a))(rev(getAppArgs b))|_=>S.ret false end)
    else S.ret false|_,_=>S.ret false end.
Definition defeqOffsetI r d a b:S.CheckCM(option bool):=
  if CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b then S.ret(Some true)else
  if CoreDefEq.isLit a&&CoreDefEq.isLit b then S.ret None else
  match CoreDefEq.natPred a,CoreDefEq.natPred b with
  |Some x,Some y=>S.bind(C.defeq r d x y)(fun ok=>S.ret(Some ok))|_,_=>S.ret None end.
Definition tryUnfoldProjAppI r d e:S.CheckCM(option Expr):=
  if CoreDefEq.headIsProj e then S.bind(C.whnfCore r false d e)(fun e'=>
    S.ret(if eqExpr e' e then None else Some e'))else S.ret None.

Theorem bool_refines fe r q d a:C.Related fe r q->S.Same fe(boolTrueShortcutI r d a)(SourceDiagnosticEqualityBasics.boolTrueShortcutI q d a).
Proof. intro Same;unfold boolTrueShortcutI,SourceDiagnosticEqualityBasics.boolTrueShortcutI;apply S.bind_same;[apply(C.related_whnf fe r q Same)|intro;apply S.ret_same]. Qed.
Theorem spine_refines fe r q d a b:C.Related fe r q->S.Same fe(defeqSpineI r d a b)(SourceDiagnosticEqualityBasics.defeqSpineI q d a b).
Proof.
 intro Same;unfold defeqSpineI,SourceDiagnosticEqualityBasics.defeqSpineI;destruct(getAppFn a);try apply S.ret_same.
 destruct(getAppFn b);try apply S.ret_same.
 destruct(Name_eqb n n0&&(length(getAppArgs a)=?length(getAppArgs b)));[|apply S.ret_same].
 apply S.bind_same;[apply E.levelList_same|intros[[]|];try apply S.ret_same;apply I.list_refines;exact Same].
Qed.
Theorem offset_refines fe r q d a b:C.Related fe r q->S.Same fe(defeqOffsetI r d a b)(SourceDiagnosticEqualityBasics.defeqOffsetI q d a b).
Proof.
 intro Same;unfold defeqOffsetI,SourceDiagnosticEqualityBasics.defeqOffsetI.
 destruct(CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b);[apply S.ret_same|].
 destruct(CoreDefEq.isLit a&&CoreDefEq.isLit b);[apply S.ret_same|].
 destruct(CoreDefEq.natPred a)as[x|];[|apply S.ret_same].
 destruct(CoreDefEq.natPred b)as[y|];[|apply S.ret_same].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro;apply S.ret_same].
Qed.
Theorem projection_refines fe r q d e:C.Related fe r q->S.Same fe(tryUnfoldProjAppI r d e)(SourceDiagnosticEqualityBasics.tryUnfoldProjAppI q d e).
Proof.
 intro Same;unfold tryUnfoldProjAppI,SourceDiagnosticEqualityBasics.tryUnfoldProjAppI;destruct(CoreDefEq.headIsProj e);[|apply S.ret_same].
 apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro;apply S.ret_same].
Qed.
End SourcePromiseEqualityBasics.
Print Assumptions SourcePromiseEqualityBasics.spine_refines.
Print Assumptions SourcePromiseEqualityBasics.offset_refines.
