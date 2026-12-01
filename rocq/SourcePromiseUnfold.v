(** Actual definition unfolding reads the head before testing universe
    arity, then uses the lazy stored-value memo. It does not unfold
    theorems or opaque declarations and retains the application spine. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticStored SourceDiagnosticUnfold SourcePromiseState SourcePromiseStored.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseUnfold.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticState.
Definition head name levels args:S.CheckCM(option Expr):=S.bind(S.constant name)(fun found=>match found with
 |Some(CIDefn cv _ _)=>if List.length levels=?List.length(cv_lparams cv)then
 S.bind(SourcePromiseStored.values name levels)(fun value=>S.ret(Some(mkAppN value args)))else S.ret None
 |_=>S.ret None end).
Definition unfoldDefinition e:S.CheckCM(option Expr):=match getAppFn e with EConst name levels=>head name levels(getAppArgs e)|_=>S.ret None end.
Theorem head_same fe name levels args:S.Same fe(head name levels args)
 (match SourceIndex.find fe name with
 |Some(CIDefn cv _ _)=>if List.length levels=?List.length(cv_lparams cv)then
 D.bind(SourceDiagnosticStored.values fe name levels)(fun value=>D.ret(Some(mkAppN value args)))else D.ret None
 |_=>D.ret None end).
Proof.
 change(S.Same fe(head name levels args)(D.bind(D.ret(SourceIndex.find fe name))(fun found=>match found with
 |Some(CIDefn cv _ _)=>if List.length levels=?List.length(cv_lparams cv)then
 D.bind(SourceDiagnosticStored.values fe name levels)(fun value=>D.ret(Some(mkAppN value args)))else D.ret None
 |_=>D.ret None end))).
 unfold head;apply S.bind_same;[apply S.constant_same|].
 intros[ci|];[destruct ci|];try apply S.ret_same.
 destruct(List.length levels=?List.length(cv_lparams val));[|apply S.ret_same].
 apply S.bind_same;[apply SourcePromiseStored.values_same|intro;apply S.ret_same].
Qed.
Theorem same fe e:S.Same fe(unfoldDefinition e)(SourceDiagnosticUnfold.unfoldDefinition fe e).
Proof. unfold unfoldDefinition,SourceDiagnosticUnfold.unfoldDefinition;destruct(getAppFn e);first[apply S.ret_same|apply head_same]. Qed.
End SourcePromiseUnfold.
Print Assumptions SourcePromiseUnfold.same.
