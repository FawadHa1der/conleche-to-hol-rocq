(** Actual parallel-install valueStep with the complete source diagnostic.
    Native definitions and trusted reduction declarations retain the same
    immediate-checker dispatch, and theorem bodies remain untouched. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceIndex SourceTrustStage SourceCheckerSplit
 SourceValueInstall SourceDiagnosticGuards SourceDiagnosticResult SourceDiagnosticViewGuards.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticValueInstall.
Module R:=SourceDiagnosticResult.
Module G:=SourceDiagnosticGuards.
Module V:=SourceValueInstall.
Definition guards fe cv val:=R.bind(G.header fe cv)(fun _=>G.value fe cv val).
Definition valueStep fe d:option(R.Result(ConstantInfo*SourceCheckerSplit.ValueGroup)):=match d with
 |DeclDefn cv val hint=>if Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames
   then None else Some(R.bind(guards fe cv val)(fun _=>R.ret(CIDefn cv val hint,V.group SourceCheckerSplit.DefinitionValue cv val)))
 |DeclThm cv val=>Some(R.bind(G.header fe cv)(fun _=>R.ret(CIThm cv,V.group SourceCheckerSplit.TheoremValue cv val)))
 |DeclOpaque cv val=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then None
   else Some(R.bind(guards fe cv val)(fun _=>R.ret(CIAxiom cv,V.group SourceCheckerSplit.OpaqueValue cv val)))
 |_=>None end.
Theorem guards_erase fe cv val:R.erase(guards fe cv val)=V.guards fe cv val.
Proof. unfold guards,V.guards;rewrite R.erase_bind,G.header_erase,G.value_erase;reflexivity. Qed.
Theorem erase fe d:option_map(fun r=>R.erase r)(valueStep fe d)=V.valueStep fe d.
Proof.
 destruct d;cbn[valueStep V.valueStep];try reflexivity.
 - destruct(Name_mem(cv_name val)CoreNative.CoreNative.natOpNames||Name_mem(cv_name val)CoreNative.CoreNative.natDivModNames);[reflexivity|].
   cbn[option_map];rewrite R.erase_bind,guards_erase;reflexivity.
 - cbn[option_map];rewrite R.erase_bind,G.header_erase;reflexivity.
 - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames);[reflexivity|].
   cbn[option_map];rewrite R.erase_bind,guards_erase;reflexivity.
Qed.
Theorem same a b:(forall n,SourceIndex.find a n=SourceIndex.find b n)->forall d,valueStep a d=valueStep b d.
Proof.
 intros Same d;destruct d;cbn[valueStep];try reflexivity.
 all:unfold guards;rewrite(SourceDiagnosticViewGuards.header a b Same).
 all:try rewrite(SourceDiagnosticViewGuards.value a b Same);reflexivity.
Qed.
End SourceDiagnosticValueInstall.
Print Assumptions SourceDiagnosticValueInstall.erase.
Print Assumptions SourceDiagnosticValueInstall.same.
