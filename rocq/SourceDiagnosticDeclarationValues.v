(** Immediate declaration checks use the same rich indexed header and
    value guards as installation, but run full type checks at this point.
    The caller selects the source definition/opaque mismatch wording. *)
From ConLeche Require Import Syntax CachedIndexedValues
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticValues SourceDiagnosticInstall SourceDiagnosticGuards.
Unset Implicit Arguments.
Module SourceDiagnosticDeclarationValues.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module V:=SourceDiagnosticValues.
Definition constant r fe cv:=S.bind(S.lift(SourceDiagnosticGuards.header fe cv))(fun _=>
 S.bind(V.typeCheck r cv)(fun _=>S.ret tt)).
Definition value r kind fe cv val:=S.bind(S.lift(SourceDiagnosticGuards.value fe cv val))(fun _=>V.valueCheck r kind cv val).
Theorem constant_refines r q fe cv:C.Related r q->S.Refines(constant r fe cv)(CachedIndexedValues.constant q fe cv).
Proof.
 intro Same;unfold constant,CachedIndexedValues.constant;apply S.bind_refines;[apply SourceDiagnosticInstall.header_refines|intro].
 apply S.bind_refines;[apply V.type_refines;exact Same|intro;apply S.ret_refines].
Qed.
Theorem value_refines r q kind fe cv val:C.Related r q->S.Refines(value r kind fe cv val)(CachedIndexedValues.value q fe cv val).
Proof.
 intro Same;unfold value,CachedIndexedValues.value;apply S.bind_refines;
 [apply SourceDiagnosticInstall.value_refines|intro;apply V.value_refines;exact Same].
Qed.
End SourceDiagnosticDeclarationValues.
Print Assumptions SourceDiagnosticDeclarationValues.constant_refines.
Print Assumptions SourceDiagnosticDeclarationValues.value_refines.
