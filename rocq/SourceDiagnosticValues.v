(** Full deferred-value diagnostics, at the actual shared cache state.
    Type inference, proposition checks and conversion execute in the source
    order. Erasure is the existing group checker for the erased core record. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall LevelCompare SourceCheckerSplit CachedDeclarationChecks
 CachedIndexedValues SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticGuards
 ScanTypes DisplayName.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticValues.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Definition text:=ScanTypes.bytes.
Definition kindWord kind:=match kind with SourceCheckerSplit.DefinitionValue=>text("definition"%string)
 |SourceCheckerSplit.TheoremValue=>text("theorem"%string)|SourceCheckerSplit.OpaqueValue=>text("opaque"%string)end.
Definition typeCheck r cv:=S.bind(C.infer r 0(cv_type cv))(C.ensureSort r 0).
Definition valueCheck r kind cv val:=S.bind(C.infer r 0 val)(fun vt=>
 S.bind(C.defeq r 0 vt(cv_type cv))(fun ok=>S.lift(R.guard ok Invalid CoreReductionUnsupported
 (text("type mismatch in "%string)++kindWord kind++text(" "%string)++DisplayName.render(cv_name cv))))).
Definition levelComparison(o:option bool):R.Result bool:=match o with Some b=>R.ret b
 |None=>R.fail Exhausted UniverseMismatch(text("resource limit: fuel exhausted: level comparison"%string))end.
Definition theoremGuards fe cv val u:=R.bind(levelComparison(UniverseCompare.isEquiv u LZero))(fun ok=>
 R.bind(R.guard ok Invalid UniverseMismatch(text("type of theorem "%string)++DisplayName.render(cv_name cv)++text(" is not a proposition"%string)))
 (fun _=>SourceDiagnosticGuards.value fe cv val)).
Definition group r fe(g:SourceCheckerSplit.ValueGroup):=
 S.bind(typeCheck r(SourceCheckerSplit.header g))(fun u=>
 S.bind(S.lift(match SourceCheckerSplit.kind g with SourceCheckerSplit.TheoremValue=>theoremGuards fe(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)u
 |_=>R.ret tt end))(fun _=>valueCheck r(SourceCheckerSplit.kind g)(SourceCheckerSplit.header g)(SourceCheckerSplit.value g))).
Lemma lift_same A(x:R.Result A)(y:Result A):R.erase x=y->S.Refines(S.lift x)(CachedDeclarationChecks.lift y).
Proof. intro Equal;subst y;apply S.lift_refines. Qed.
Theorem type_erasure r cv:S.Refines(typeCheck r cv)(CachedDeclarationChecks.typeI(C.erase r)cv).
Proof. unfold typeCheck,CachedDeclarationChecks.typeI;apply S.bind_refines;[intro s;reflexivity|intro;apply C.ensure_sort]. Qed.
Theorem value_erasure r kind cv val:S.Refines(valueCheck r kind cv val)(CachedDeclarationChecks.valueI(C.erase r)cv val).
Proof.
 unfold valueCheck,CachedDeclarationChecks.valueI;apply S.bind_refines;[intro s;reflexivity|intro vt].
 apply S.bind_refines;[intro s;reflexivity|intro ok;apply lift_same;apply R.erase_guard].
Qed.
Theorem theorem_erasure fe cv val u:R.erase(theoremGuards fe cv val u)=CachedIndexedValues.theoremGuards fe cv val u.
Proof.
 unfold theoremGuards,CachedIndexedValues.theoremGuards;destruct(UniverseCompare.isEquiv u LZero)as[[]|];
 cbn[levelComparison R.bind R.guard R.ret R.erase liftFueled unwrap bind guard ret];try reflexivity;apply SourceDiagnosticGuards.value_erase.
Qed.
Theorem group_erasure r fe g:S.Refines(group r fe g)(CachedIndexedValues.group(C.erase r)fe g).
Proof.
 unfold group,CachedIndexedValues.group;apply S.bind_refines;[apply type_erasure|intro u].
 apply S.bind_refines;[apply lift_same;destruct(SourceCheckerSplit.kind g);try reflexivity;apply theorem_erasure|intro;apply value_erasure].
Qed.
Theorem type_refines r q cv:C.Related r q->S.Refines(typeCheck r cv)(CachedDeclarationChecks.typeI q cv).
Proof.
 intro Same;unfold typeCheck,CachedDeclarationChecks.typeI;apply S.bind_refines;[exact(C.related_infer r q Same 0(cv_type cv))|intro;apply C.sort_refines;exact Same].
Qed.
Theorem value_refines r q kind cv val:C.Related r q->S.Refines(valueCheck r kind cv val)(CachedDeclarationChecks.valueI q cv val).
Proof.
 intro Same;unfold valueCheck,CachedDeclarationChecks.valueI;apply S.bind_refines;[exact(C.related_infer r q Same 0 val)|intro vt].
 apply S.bind_refines;[exact(C.related_defeq r q Same 0 vt(cv_type cv))|intro ok;apply lift_same;apply R.erase_guard].
Qed.
Theorem group_refines r q fe g:C.Related r q->S.Refines(group r fe g)(CachedIndexedValues.group q fe g).
Proof.
 intro Same;unfold group,CachedIndexedValues.group;apply S.bind_refines;[apply type_refines;exact Same|intro u].
 apply S.bind_refines;[apply lift_same;destruct(SourceCheckerSplit.kind g);try reflexivity;apply theorem_erasure|intro;apply value_refines;exact Same].
Qed.
End SourceDiagnosticValues.
Print Assumptions SourceDiagnosticValues.group_erasure.
