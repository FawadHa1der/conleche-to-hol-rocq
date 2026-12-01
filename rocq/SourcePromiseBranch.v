(** A deferred boolean guard evaluates only its selected source branch.
    This supports native and lazy-delta tests without prefetching either
    branch's dependencies. *)
From ConLeche Require Import SourceIndex SourceDiagnosticState SourcePromiseQueryProgram SourcePromiseState.
Unset Implicit Arguments.
Module SourcePromiseBranch.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticState.
Definition choose{A}(test:Q.Program bool)(yes no:S.CheckCM A):S.CheckCM A:=S.bind(S.reads test)(fun value=>if value then yes else no).
Theorem same A fe test(yes no:S.CheckCM A)(sourceYes sourceNo:D.CheckCM A):
 S.Same fe yes sourceYes->S.Same fe no sourceNo->
 S.Same fe(choose test yes no)(if Q.interpret bool test(SourceIndex.find fe)(SourceIndex.rawTable fe)then sourceYes else sourceNo).
Proof.
 intros Yes No;change(S.Same fe(choose test yes no)
 (D.bind(D.ret(Q.interpret bool test(SourceIndex.find fe)(SourceIndex.rawTable fe)))(fun value=>if value then sourceYes else sourceNo))).
 unfold choose;apply S.bind_same;[apply S.reads_same|intros[];assumption].
Qed.
Theorem source A fe test condition(yes no:S.CheckCM A)(sourceYes sourceNo:D.CheckCM A):
 Q.interpret bool test(SourceIndex.find fe)(SourceIndex.rawTable fe)=condition->
 S.Same fe yes sourceYes->S.Same fe no sourceNo->S.Same fe(choose test yes no)(if condition then sourceYes else sourceNo).
Proof. intros Equal Yes No;rewrite<-Equal;apply same;assumption. Qed.
End SourcePromiseBranch.
Print Assumptions SourcePromiseBranch.source.
