(** Rich equality helpers keep the source's differing treatment of an
    undecided level comparison: spine congruence returns false. Offset and
    projection queries propagate full recursive errors. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax CoreLiteralGuards CoreDefEq CachedEqualityBasics
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEffects SourceDiagnosticIotaChecks.
Import ListNotations CoreLiteralGuards.
Unset Implicit Arguments.
Module SourceDiagnosticEqualityBasics.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module E:=SourceDiagnosticEffects.
Module I:=SourceDiagnosticIotaChecks.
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

Theorem bool_refines r q d a:C.Related r q->S.Refines(boolTrueShortcutI r d a)(CachedEqualityBasics.boolTrueShortcutI q d a).
Proof. intro Same;unfold boolTrueShortcutI,CachedEqualityBasics.boolTrueShortcutI;apply S.bind_refines;[apply(C.related_whnf r q Same)|intro;apply S.ret_refines]. Qed.
Theorem spine_refines r q d a b:C.Related r q->S.Refines(defeqSpineI r d a b)(CachedEqualityBasics.defeqSpineI q d a b).
Proof.
 intro Same;unfold defeqSpineI,CachedEqualityBasics.defeqSpineI;destruct(getAppFn a);try apply S.ret_refines.
 destruct(getAppFn b);try apply S.ret_refines.
 destruct(Name_eqb n n0&&(length(getAppArgs a)=?length(getAppArgs b)));[|apply S.ret_refines].
 apply S.bind_refines;[apply E.list_refines|intros[[]|];try apply S.ret_refines;apply I.list_refines;exact Same].
Qed.
Theorem offset_refines r q d a b:C.Related r q->S.Refines(defeqOffsetI r d a b)(CachedEqualityBasics.defeqOffsetI q d a b).
Proof.
 intro Same;unfold defeqOffsetI,CachedEqualityBasics.defeqOffsetI.
 destruct(CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b);[apply S.ret_refines|].
 destruct(CoreDefEq.isLit a&&CoreDefEq.isLit b);[apply S.ret_refines|].
 destruct(CoreDefEq.natPred a)as[x|];[|apply S.ret_refines].
 destruct(CoreDefEq.natPred b)as[y|];[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intro;apply S.ret_refines].
Qed.
Theorem projection_refines r q d e:C.Related r q->S.Refines(tryUnfoldProjAppI r d e)(CachedEqualityBasics.tryUnfoldProjAppI q d e).
Proof.
 intro Same;unfold tryUnfoldProjAppI,CachedEqualityBasics.tryUnfoldProjAppI;destruct(CoreDefEq.headIsProj e);[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro;apply S.ret_refines].
Qed.
End SourceDiagnosticEqualityBasics.
Print Assumptions SourceDiagnosticEqualityBasics.spine_refines.
Print Assumptions SourceDiagnosticEqualityBasics.offset_refines.
