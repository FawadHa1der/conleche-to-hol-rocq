(** Short-circuit optional computations over actual deferred reads. *)
From ConLeche Require Import SourceIndex BlockPositivity SourcePromiseQueryProgram.
Unset Implicit Arguments.
Module SourcePromiseOption.
Module Q:=SourcePromiseQueryProgram.
Definition Program A:=Q.Program(option A).
Definition pure{A}(value:option A):Program A:=Q.ret _ value.
Definition bind{A B}(first:Program A)(next:A->Program B):Program B:=
 Q.bind _ _ first(fun found=>match found with None=>pure None|Some value=>next value end).
Definition Same{A}fe(program:Program A)(source:option A):=
 Q.interpret _ program(SourceIndex.find fe)(SourceIndex.rawTable fe)=source.
Theorem bind_same A B fe(first:Program A)source(next:A->Program B)following:
 Same fe first source->(forall value,Same fe(next value)(following value))->
 Same fe(bind first next)(BlockPositivity.optionBind source following).
Proof. unfold Same,bind;intros First Next;rewrite Q.bind_interpret,First;destruct source;[apply Next|reflexivity]. Qed.
End SourcePromiseOption.
Print Assumptions SourcePromiseOption.bind_same.
