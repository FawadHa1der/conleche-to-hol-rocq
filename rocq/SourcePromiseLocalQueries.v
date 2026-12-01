(** Exact local pushes and projection tables act on arbitrary checker
    query programs. Local answers do not force promises; misses preserve
    the original worker query and its visibility boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourcePromiseQueryProgram SourcePromiseQuerySubstitution SourcePromiseLocalIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseLocalQueries.
Module Q:=SourcePromiseQueryProgram.
Module L:=SourcePromiseLocalIndex.
Definition raw name:=Q.table(option ProjTable)name(fun answer=>Q.ret(option ProjTable)answer).
Definition pushed A added(program:Q.Program A):=SourcePromiseQuerySubstitution.substitute A program(L.find added)raw.
Theorem pushed_exact A fe added program:SourceIndexBelow.Below fe->
 Q.interpret A(pushed A added program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret A program(SourceIndex.find(L.extend fe added))(SourceIndex.rawTable(L.extend fe added)).
Proof.
 intro Below;unfold pushed;rewrite SourcePromiseQuerySubstitution.exact;apply Q.congruent.
 - intro name;apply L.exact;exact Below.
 - intro name;cbn[raw Q.interpret];symmetry;apply L.raw.
Qed.
Definition constant name:=Q.constant(option ConstantInfo)name(fun answer=>Q.ret(option ConstantInfo)answer).
Definition tableRead item name:=if Name_eqb(pt_structName item)name then Q.ret(option ProjTable)(Some item)else raw name.
Definition withTable A item(program:Q.Program A):=SourcePromiseQuerySubstitution.substitute A program constant(tableRead item).
Theorem table_exact A fe item program:
 Q.interpret A(withTable A item program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret A program(SourceIndex.find(SourceIndex.pushTable fe item))(SourceIndex.rawTable(SourceIndex.pushTable fe item)).
Proof.
 unfold withTable;rewrite SourcePromiseQuerySubstitution.exact;apply Q.congruent.
 - intro name;reflexivity.
 - intro name;unfold tableRead;cbn[SourceIndex.rawTable SourceIndex.pushTable SourceIndex.tableIndex find_table];destruct(Name_eqb(pt_structName item)name);reflexivity.
Qed.
Fixpoint withTables A items(program:Q.Program A):Q.Program A:=match items with []=>program|item::rest=>withTable A item(withTables A rest program)end.
Theorem tables_exact A items:forall fe program,
 Q.interpret A(withTables A items program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret A program(SourceIndex.find(SourceIndex.pushTables items fe))(SourceIndex.rawTable(SourceIndex.pushTables items fe)).
Proof. induction items;intros fe program;[reflexivity|cbn[withTables SourceIndex.pushTables];rewrite table_exact;apply IHitems]. Qed.
End SourcePromiseLocalQueries.
Print Assumptions SourcePromiseLocalQueries.pushed_exact.
