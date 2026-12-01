(** Value checks keep their exact source diagnostics and cache order.
    Theorem-body guards query only after type/proposition checks succeed. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall SourceIndex LevelCompare SourceCheckerSplit SourceDiagnosticResult
 DisplayName SourceDiagnosticState SourceDiagnosticValues SourceDiagnosticGuards SourcePromiseState SourcePromiseCore
 SourcePromiseQueryProgram SourcePromiseDiagnosticGuards.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseValues.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseDiagnosticGuards.
Module D:=SourceDiagnosticValues.
Definition typeCheck r cv:=S.bind(C.infer r 0(cv_type cv))(C.ensureSort r 0).
Definition valueCheck r kind cv val:=S.bind(C.infer r 0 val)(fun vt=>
 S.bind(C.defeq r 0 vt(cv_type cv))(fun ok=>S.lift(R.guard ok Invalid CoreReductionUnsupported
 (D.text("type mismatch in "%string)++D.kindWord kind++D.text(" "%string)++DisplayName.render(cv_name cv))))).
Definition theoremGuards cv val u:=G.bind bool unit(G.pure bool(D.levelComparison(UniverseCompare.isEquiv u LZero)))(fun ok=>
 G.bind unit unit(G.guard ok Invalid UniverseMismatch(D.text("type of theorem "%string)++DisplayName.render(cv_name cv)++D.text(" is not a proposition"%string)))
 (fun _=>G.value cv val)).
Definition group r(g:SourceCheckerSplit.ValueGroup):=
 S.bind(typeCheck r(SourceCheckerSplit.header g))(fun u=>
 S.bind(S.query(match SourceCheckerSplit.kind g with
 |SourceCheckerSplit.TheoremValue=>theoremGuards(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)u
 |_=>G.pure unit(R.ret tt)end))(fun _=>valueCheck r(SourceCheckerSplit.kind g)(SourceCheckerSplit.header g)(SourceCheckerSplit.value g))).
Theorem type_same fe r q cv:C.Related fe r q->S.Same fe(typeCheck r cv)(D.typeCheck q cv).
Proof. intro Same;unfold typeCheck,D.typeCheck;apply S.bind_same;[apply(C.related_infer fe r q Same)|intro;apply C.sort_same;exact Same]. Qed.
Theorem value_same fe r q kind cv val:C.Related fe r q->S.Same fe(valueCheck r kind cv val)(D.valueCheck q kind cv val).
Proof.
 intro Same;unfold valueCheck,D.valueCheck;apply S.bind_same;[apply(C.related_infer fe r q Same)|intro vt].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro;apply S.lift_same].
Qed.
Theorem theorem_exact fe cv val u:Q.interpret (R.Result unit)(theoremGuards cv val u)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.theoremGuards fe cv val u.
Proof.
 unfold theoremGuards,D.theoremGuards.
 rewrite G.bind_exact.
 change(R.bind(D.levelComparison(UniverseCompare.isEquiv u LZero))
 (fun ok=>Q.interpret(R.Result unit)(G.bind unit unit
 (G.guard ok Invalid UniverseMismatch(D.text("type of theorem "%string)++DisplayName.render(cv_name cv)++D.text(" is not a proposition"%string)))
 (fun _=>G.value cv val))(SourceIndex.find fe)(SourceIndex.rawTable fe))=
 R.bind(D.levelComparison(UniverseCompare.isEquiv u LZero))(fun ok=>
 R.bind(R.guard ok Invalid UniverseMismatch(D.text("type of theorem "%string)++DisplayName.render(cv_name cv)++D.text(" is not a proposition"%string)))
 (fun _=>SourceDiagnosticGuards.value fe cv val))).
 destruct(D.levelComparison(UniverseCompare.isEquiv u LZero))as[error|ok];[reflexivity|].
 cbn[R.bind];rewrite G.bind_exact.
 destruct ok;[change(Q.interpret(R.Result unit)(G.value cv val)(SourceIndex.find fe)(SourceIndex.rawTable fe)=SourceDiagnosticGuards.value fe cv val);apply G.value_exact|reflexivity].
Qed.
Theorem group_same fe r q g:C.Related fe r q->S.Same fe(group r g)(D.group q fe g).
Proof.
 intro Same;unfold group,D.group;apply S.bind_same;[apply type_same;exact Same|intro u].
 apply S.bind_same;[|intro;apply value_same;exact Same].
 destruct(SourceCheckerSplit.kind g);try apply S.query_same.
 rewrite<-theorem_exact;apply S.query_same.
Qed.
End SourcePromiseValues.
Print Assumptions SourcePromiseValues.group_same.
