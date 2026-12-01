(** Immediate header/value checking uses the exact deferred guard
    program and the constructed core's stateful checks. *)
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticGuards SourceDiagnosticDeclarationValues
 SourcePromiseState SourcePromiseCore SourcePromiseValues SourcePromiseDiagnosticGuards.
Unset Implicit Arguments.
Module SourcePromiseDeclarationValues.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module V:=SourcePromiseValues.
Module G:=SourcePromiseDiagnosticGuards.
Module D:=SourceDiagnosticDeclarationValues.
Definition constant r cv:=S.bind(S.query(G.header cv))(fun _=>S.bind(V.typeCheck r cv)(fun _=>S.ret tt)).
Definition value r kind cv val:=S.bind(S.query(G.value cv val))(fun _=>V.valueCheck r kind cv val).
Theorem constant_same fe r q cv:C.Related fe r q->S.Same fe(constant r cv)(D.constant q fe cv).
Proof.
 intro Same;unfold constant,D.constant;apply S.bind_same;[rewrite<-G.header_exact;apply S.query_same|intro].
 apply S.bind_same;[apply V.type_same;exact Same|intro;apply S.ret_same].
Qed.
Theorem value_same fe r q kind cv val:C.Related fe r q->S.Same fe(value r kind cv val)(D.value q kind fe cv val).
Proof.
 intro Same;unfold value,D.value;apply S.bind_same;[rewrite<-G.value_exact;apply S.query_same|intro;apply V.value_same;exact Same].
Qed.
End SourcePromiseDeclarationValues.
Print Assumptions SourcePromiseDeclarationValues.constant_same.
Print Assumptions SourcePromiseDeclarationValues.value_same.
