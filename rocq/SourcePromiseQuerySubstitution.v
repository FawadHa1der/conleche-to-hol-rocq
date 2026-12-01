(** Replace each lookup by its exact local-index query program. This
    preserves query order and branches while allowing generated local
    declarations to answer reads without forcing an external promise. *)
From ConLeche Require Import Syntax SourcePromiseQueryProgram.
Unset Implicit Arguments.
Module SourcePromiseQuerySubstitution.
Module Q:=SourcePromiseQueryProgram.
Fixpoint substitute A(program:Q.Program A)
 (constants:Name->Q.Program(option ConstantInfo))(tables:Name->Q.Program(option ProjTable)):Q.Program A:=match program with
 |Q.ret _ value=>Q.ret A value
 |Q.constant _ name next=>Q.bind(option ConstantInfo)A(constants name)(fun answer=>substitute A(next answer)constants tables)
 |Q.table _ name next=>Q.bind(option ProjTable)A(tables name)(fun answer=>substitute A(next answer)constants tables)end.
Theorem exact A program constants tables outsideConstants outsideTables:
 Q.interpret A(substitute A program constants tables)outsideConstants outsideTables=
 Q.interpret A program(fun name=>Q.interpret(option ConstantInfo)(constants name)outsideConstants outsideTables)
 (fun name=>Q.interpret(option ProjTable)(tables name)outsideConstants outsideTables).
Proof.
 induction program as[value|name next IH|name next IH];cbn[substitute Q.interpret];[reflexivity| |].
 - rewrite Q.bind_interpret;apply IH.
 - rewrite Q.bind_interpret;apply IH.
Qed.
End SourcePromiseQuerySubstitution.
Print Assumptions SourcePromiseQuerySubstitution.exact.
