(** Only the actual native-definition and compiler-trust opaque arms
    bypass valueStep. The selected query program performs the source
    cache flush, complete checks and exact local push. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreNative SourceTrustStage SourceIndex SourceIndexBelow
 SourceDiagnosticComplete SourceDiagnosticImmediate SourceDiagnosticValueInstall
 SourcePromiseState SourcePromiseExecutable SourcePromiseNat SourcePromiseReduce SourcePromiseMappedState SourcePromiseLocalIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseNativeInstall.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Definition body mode fuel pins d:option(S.CheckCM(list ConstantInfo)):=let r:=SourcePromiseExecutable.knot mode fuel in match d with
 |DeclDefn cv value hint=>if Name_mem(cv_name cv)CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.natDivModNames
 then Some(SourcePromiseNat.check r pins cv value hint)else None
 |DeclOpaque cv value=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then Some(SourcePromiseReduce.check r cv value)else None
 |_=>None end.
Definition program mode fuel pins d:=option_map(fun check=>S.bind S.flush(fun _=>check))(body mode fuel pins d).
Theorem selected mode fuel pins fe d check:program mode fuel pins d=Some check->
 SourceDiagnosticValueInstall.valueStep fe d=None /\
 (SourceIndexBelow.Below fe->M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)check
 (SourceDiagnosticComplete.step mode fuel pins fe d)).
Proof.
 unfold program,body;destruct d;cbn[option_map];try discriminate.
 - destruct(Name_mem(cv_name val)CoreNative.natOpNames||Name_mem(cv_name val)CoreNative.natDivModNames)eqn:Native;[|discriminate].
   intro Selected;injection Selected;intro Equal;subst check;split.
   + cbn[SourceDiagnosticValueInstall.valueStep];rewrite Native;reflexivity.
   + intro Below;unfold SourceDiagnosticComplete.step,SourceDiagnosticComplete.check,SourceDiagnosticImmediate.check.
     apply M.bind_same;[apply S.flush_same|intro;apply SourcePromiseNat.check_same;[apply SourcePromiseExecutable.knot_related|exact Below]].
 - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames)eqn:Native;[|discriminate].
   intro Selected;injection Selected;intro Equal;subst check;split.
   + cbn[SourceDiagnosticValueInstall.valueStep];rewrite Native;reflexivity.
   + intro Below;unfold SourceDiagnosticComplete.step,SourceDiagnosticComplete.check,SourceDiagnosticImmediate.check.
     apply M.bind_same;[apply S.flush_same|intro;apply SourcePromiseReduce.check_same;[apply SourcePromiseExecutable.knot_related|exact Below]].
Qed.
End SourcePromiseNativeInstall.
Print Assumptions SourcePromiseNativeInstall.selected.
