(** Actual cached native-Nat dispatch with its complete decline message.
    Operand order and the first-literal gate are retained; failure payloads
    come from the executed branch, not a diagnostic rerun. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreNative CachedNative CachedGuards CachedIndexedInference
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore DisplayName ScanTypes.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticNative.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Definition unary r d a:=S.bind(C.whnf r d a)(fun w=>S.ret(match CachedGuards.rawNatLitC w with
 |Some n=>Some(ELit(LitNat(n+1)))|None=>None end)).
Definition binary r d(finish:nat->nat->R.Result(option Expr))a b:=S.bind(C.whnf r d a)(fun wa=>
 match CachedGuards.rawNatLitC wa with None=>S.ret None|Some na=>S.bind(C.whnf r d b)(fun wb=>
 match CachedGuards.rawNatLitC wb with None=>S.ret None|Some nb=>S.lift(finish na nb)end)end).
Definition reduce r fe d e:S.CheckCM(option Expr):=match e with
 |EApp(EConst c[])a=>if Name_eqb c natSuccName&&CachedIndexedInference.natLitSupportedF fe then unary r d a else S.ret None
 |EApp(EApp(EConst c[])a)b=>if Name_mem c CoreNative.binaryNames&&CachedNative.natOpStoredF fe c then
 binary r d(fun na nb=>R.ret(CoreNative.natOpResult c na nb))a b
 else if Name_mem c CoreNative.natOpWfNames&&CachedIndexedInference.natLitSupportedF fe then
 binary r d(fun _ _=>R.fail Unsupported NativeNatUnsupported(ScanTypes.bytes("native Nat computation on literals ("%string)++DisplayName.render c++ScanTypes.bytes(")"%string)))a b
 else S.ret None
 |_=>S.ret None end.
Theorem unary_refines r q d a:C.Related r q->S.Refines(unary r d a)(CachedNative.unary q d a).
Proof. intro Same;unfold unary,CachedNative.unary;apply S.bind_refines;[exact(C.related_whnf r q Same d a)|intro;apply S.ret_refines]. Qed.
Theorem binary_refines r q d finish old a b:C.Related r q->
 (forall na nb,R.erase(finish na nb)=old na nb)->S.Refines(binary r d finish a b)(CachedNative.binary q d old a b).
Proof.
 intros Same Finish;unfold binary,CachedNative.binary;apply S.bind_refines;[exact(C.related_whnf r q Same d a)|intro wa].
 destruct(CachedGuards.rawNatLitC wa)as[na|];[|apply S.ret_refines].
 apply S.bind_refines;[exact(C.related_whnf r q Same d b)|intro wb].
 destruct(CachedGuards.rawNatLitC wb)as[nb|];[|apply S.ret_refines].
 intro s;rewrite <-(Finish na nb);apply S.lift_refines.
Qed.
Theorem reduce_refines r q fe d e:C.Related r q->S.Refines(reduce r fe d e)(CachedNative.reduceNatI q fe d e).
Proof.
 intro Same;destruct e as[bi|fi ann|u|c us|f b|dom body|dom body|ty val body|lit|sn i subject];try(intro s;reflexivity).
 destruct f as[bi|fi ann|u|c us|head a|dom body|dom body|ty val body|lit|sn i subject];try(intro s;reflexivity).
 - destruct us as[|v vs];[|intro s;reflexivity].
   cbn[reduce CachedNative.reduceNatI];destruct(Name_eqb c natSuccName&&CachedIndexedInference.natLitSupportedF fe);[apply unary_refines;exact Same|apply S.ret_refines].
 - destruct head as[bi|fi ann|u|c us|f a0|dom body|dom body|ty val body|lit|sn i subject];try(intro s;reflexivity).
   destruct us as[|v vs];[|intro s;reflexivity].
   cbn[reduce CachedNative.reduceNatI];destruct(Name_mem c CoreNative.binaryNames&&CachedNative.natOpStoredF fe c).
   + apply binary_refines;[exact Same|intros;reflexivity].
   + destruct(Name_mem c CoreNative.natOpWfNames&&CachedIndexedInference.natLitSupportedF fe);[apply binary_refines;[exact Same|intros;reflexivity]|apply S.ret_refines].
Qed.
End SourceDiagnosticNative.
Print Assumptions SourceDiagnosticNative.reduce_refines.
