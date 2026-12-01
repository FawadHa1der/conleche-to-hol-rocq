(** Native arithmetic dispatch retains its exact query and operand order.
    Name guards precede stored-definition or literal-support reads, and
    the second operand is normalized only after the first is a raw Nat. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreNative CachedNative CachedGuards CachedIndexedInference DisplayName ScanTypes
 SourceDiagnosticResult SourceDiagnosticNative SourcePromiseQueryProgram SourcePromiseState SourcePromiseCore SourcePromiseGuardQueries SourcePromiseBranch.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseNative.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module G:=SourcePromiseGuardQueries.
Module B:=SourcePromiseBranch.
Module D:=SourceDiagnosticNative.
Definition unary r d a:=S.bind(C.whnf r d a)(fun w=>S.ret(match CachedGuards.rawNatLitC w with
 |Some n=>Some(ELit(LitNat(n+1)))|None=>None end)).
Definition binary r d(finish:nat->nat->R.Result(option Expr))a b:=S.bind(C.whnf r d a)(fun wa=>
 match CachedGuards.rawNatLitC wa with None=>S.ret None|Some na=>S.bind(C.whnf r d b)(fun wb=>
 match CachedGuards.rawNatLitC wb with None=>S.ret None|Some nb=>S.lift(finish na nb)end)end).
Definition successor c:=G.andThen(Q.ret bool(Name_eqb c natSuccName))G.natSupport.
Definition stored c:=G.andThen(Q.ret bool(Name_mem c CoreNative.binaryNames))
 (G.test c(fun found=>match found with Some(CIDefn _ _ _)=>true|_=>false end)).
Definition wellFounded c:=G.andThen(Q.ret bool(Name_mem c CoreNative.natOpWfNames))G.natSupport.
Definition reduce r d e:S.CheckCM(option Expr):=match e with
 |EApp(EConst c[])a=>B.choose(successor c)(unary r d a)(S.ret None)
 |EApp(EApp(EConst c[])a)b=>B.choose(stored c)(binary r d(fun na nb=>R.ret(CoreNative.natOpResult c na nb))a b)
 (B.choose(wellFounded c)(binary r d(fun _ _=>R.fail Unsupported NativeNatUnsupported
 (ScanTypes.bytes("native Nat computation on literals ("%string)++DisplayName.render c++ScanTypes.bytes(")"%string)))a b)(S.ret None))
 |_=>S.ret None end.
Theorem successor_exact fe c:Q.interpret bool(successor c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Name_eqb c natSuccName&&CachedIndexedInference.natLitSupportedF fe.
Proof. unfold successor;rewrite G.and_exact,G.nat_exact;reflexivity. Qed.
Theorem stored_exact fe c:Q.interpret bool(stored c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Name_mem c CoreNative.binaryNames&&CachedNative.natOpStoredF fe c.
Proof. unfold stored;rewrite G.and_exact;reflexivity. Qed.
Theorem wf_exact fe c:Q.interpret bool(wellFounded c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Name_mem c CoreNative.natOpWfNames&&CachedIndexedInference.natLitSupportedF fe.
Proof. unfold wellFounded;rewrite G.and_exact,G.nat_exact;reflexivity. Qed.
Theorem unary_same fe r q d a:C.Related fe r q->S.Same fe(unary r d a)(D.unary q d a).
Proof. intro Same;unfold unary,D.unary;apply S.bind_same;[exact(C.related_whnf fe r q Same d a)|intro;apply S.ret_same]. Qed.
Theorem binary_same fe r q d finish a b:C.Related fe r q->S.Same fe(binary r d finish a b)(D.binary q d finish a b).
Proof.
 intro Same;unfold binary,D.binary;apply S.bind_same;[exact(C.related_whnf fe r q Same d a)|intro wa].
 destruct(CachedGuards.rawNatLitC wa)as[na|];[|apply S.ret_same].
 apply S.bind_same;[exact(C.related_whnf fe r q Same d b)|intro wb].
 destruct(CachedGuards.rawNatLitC wb)as[nb|];[apply S.lift_same|apply S.ret_same].
Qed.
Theorem same fe r q d e:C.Related fe r q->S.Same fe(reduce r d e)(D.reduce q fe d e).
Proof.
 intro Same;destruct e as[bi|fi ann|u|c us|f b|dom body|dom body|ty val body|lit|sn i subject];try apply S.ret_same.
 destruct f as[bi|fi ann|u|c us|head a|dom body|dom body|ty val body|lit|sn i subject];try apply S.ret_same.
 - destruct us as[|v vs];[|apply S.ret_same].
   cbn[reduce D.reduce];apply B.source;[apply successor_exact|apply unary_same;exact Same|apply S.ret_same].
 - destruct head as[bi|fi ann|u|c us|f a0|dom body|dom body|ty val body|lit|sn i subject];try apply S.ret_same.
   destruct us as[|v vs];[|apply S.ret_same].
   cbn[reduce D.reduce];apply B.source;[apply stored_exact|apply binary_same;exact Same|].
   apply B.source;[apply wf_exact|apply binary_same;exact Same|apply S.ret_same].
Qed.
End SourcePromiseNative.
Print Assumptions SourcePromiseNative.same.
