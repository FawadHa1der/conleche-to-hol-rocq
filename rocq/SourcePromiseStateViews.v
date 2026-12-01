(** Local source changes reinterpret every query in an actual stateful
    program, including diagnostic failures and successor cache state. *)
From ConLeche Require Import SourceIndex SourceIndexBelow SourcePromiseQueryProgram SourcePromiseState
 SourcePromiseMappedState SourcePromiseLocalIndex SourcePromiseLocalQueries SourcePromiseOverlayQueries.
Unset Implicit Arguments.
Module SourcePromiseStateViews.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Definition transform A(translate:forall E,Q.Program E->Q.Program E)(check:S.CheckCM A):S.CheckCM A:=fun cache=>translate _ (check cache).
Theorem same A translate fe shifted(check:S.CheckCM A)source:
 (forall E program,Q.interpret E(translate E program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret E program(SourceIndex.find shifted)(SourceIndex.rawTable shifted))->
 S.Same shifted check source->S.Same fe(transform A translate check)source.
Proof. intros Reads Same cache;unfold S.interpret,transform;rewrite Reads;apply Same. Qed.
Theorem mapped A B translate fe shifted f(check:S.CheckCM A)source:
 (forall E program,Q.interpret E(translate E program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret E program(SourceIndex.find shifted)(SourceIndex.rawTable shifted))->
 M.Mapped A B shifted f check source->M.Mapped A B fe f(transform A translate check)source.
Proof. intros Reads Same cache;unfold S.interpret,transform;rewrite Reads;apply Same. Qed.
Definition pushed A added:=transform A(fun E program=>SourcePromiseLocalQueries.pushed E added program).
Definition table A item:=transform A(fun E program=>SourcePromiseLocalQueries.withTable E item program).
Definition tables A items:=transform A(fun E program=>SourcePromiseLocalQueries.withTables E items program).
Theorem pushed_same A fe added(check:S.CheckCM A)source:SourceIndexBelow.Below fe->
 S.Same(SourcePromiseLocalIndex.extend fe added)check source->S.Same fe(pushed A added check)source.
Proof. intros Below Same;apply same with(shifted:=SourcePromiseLocalIndex.extend fe added);[intros;apply SourcePromiseLocalQueries.pushed_exact;exact Below|exact Same]. Qed.
Theorem pushed_mapped A B fe added f(check:S.CheckCM A)source:SourceIndexBelow.Below fe->
 M.Mapped A B(SourcePromiseLocalIndex.extend fe added)f check source->M.Mapped A B fe f(pushed A added check)source.
Proof. intros Below Same;apply mapped with(shifted:=SourcePromiseLocalIndex.extend fe added);[intros;apply SourcePromiseLocalQueries.pushed_exact;exact Below|exact Same]. Qed.
Theorem table_mapped A B fe item f(check:S.CheckCM A)source:
 M.Mapped A B(SourceIndex.pushTable fe item)f check source->M.Mapped A B fe f(table A item check)source.
Proof. intro Same;apply mapped with(shifted:=SourceIndex.pushTable fe item);[intros;apply SourcePromiseLocalQueries.table_exact|exact Same]. Qed.
Theorem tables_mapped A B fe items f(check:S.CheckCM A)source:
 M.Mapped A B(SourceIndex.pushTables items fe)f check source->M.Mapped A B fe f(tables A items check)source.
Proof. intro Same;apply mapped with(shifted:=SourceIndex.pushTables items fe);[intros;apply SourcePromiseLocalQueries.tables_exact|exact Same]. Qed.
End SourcePromiseStateViews.
Print Assumptions SourcePromiseStateViews.pushed_mapped.
Print Assumptions SourcePromiseStateViews.tables_mapped.
