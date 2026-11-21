(** Each successful source claim advances the covered prefix by exactly
    its own chunk. Computing a held chunk and exhausted claims preserve
    coverage, including arbitrary worker interleavings. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyFineTasks SourceDependencyFineOccupancy
 SourceDependencyFineInvariant ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineCoverage.
Module T:=SourceDependencyFineTasks.
Module O:=SourceDependencyFineOccupancy.
Module I:=SourceDependencyFineInvariant.
Lemma successor key cursor:(if key<?S cursor then 1 else 0)=
 (if key<?cursor then 1 else 0)+(if key=?cursor then 1 else 0).
Proof.
 destruct(key<?S cursor)eqn:Next;destruct(key<?cursor)eqn:Before;destruct(key=?cursor)eqn:Same;
 (apply Nat.ltb_lt in Next||apply Nat.ltb_ge in Next);
 (apply Nat.ltb_lt in Before||apply Nat.ltb_ge in Before);
 (apply Nat.eqb_eq in Same||apply Nat.eqb_neq in Same);lia.
Qed.
Section Tasks.
Context(Payload Value:Type)(fine:list Payload).
Local Abbreviation W:=(T.Worker Payload Value).
Theorem claimed cursor ws w worker indexItem:
 I.Coverage Payload Value fine cursor ws->nth_error ws w=Some worker->T.phase Payload Value worker=T.Ready->
 I.Coverage Payload Value fine(S cursor)
 (ExportRoundsSet.set W ws w(T.mkWorker Payload Value(T.Held cursor indexItem)(T.receipts Payload Value worker))).
Proof.
 intros Covered At Phase key Inside.
 pose proof(O.replace_add Payload Value key ws w worker _ (if key=?cursor then 1 else 0)At(O.claim Payload Value key worker cursor indexItem Phase))as Update.
 unfold O.total in Update;rewrite Update.
 rewrite(Covered key Inside);symmetry;apply successor.
Qed.
Theorem exhausted cursor ws w worker:
 I.Coverage Payload Value fine cursor ws->length fine<=cursor->nth_error ws w=Some worker->T.phase Payload Value worker=T.Ready->
 I.Coverage Payload Value fine(S cursor)
 (ExportRoundsSet.set W ws w(T.mkWorker Payload Value T.Done(T.receipts Payload Value worker))).
Proof.
 intros Covered Outside At Phase key Inside.
 assert(Weight:O.weight Payload Value key(T.mkWorker Payload Value T.Done(T.receipts Payload Value worker))=
 O.weight Payload Value key worker+0)by(rewrite Nat.add_0_r;apply O.absent;exact Phase).
 pose proof(O.replace_add Payload Value key ws w worker _ 0 At Weight)as Update.
 unfold O.total in Update;rewrite Update,(Covered key Inside),Nat.add_0_r.
 assert(Before:(key<?cursor)=true)by(apply Nat.ltb_lt;lia).
 assert(Next:(key<?S cursor)=true)by(apply Nat.ltb_lt;lia);rewrite Before,Next;reflexivity.
Qed.
Theorem computed cursor ws w worker index item value:
 I.Coverage Payload Value fine cursor ws->nth_error ws w=Some worker->T.phase Payload Value worker=T.Held index item->
 I.Coverage Payload Value fine cursor
 (ExportRoundsSet.set W ws w(T.mkWorker Payload Value T.Ready(T.receipts Payload Value worker++[(index,value)]))).
Proof.
 intros Covered At Phase key Inside.
 assert(Weight:O.weight Payload Value key(T.mkWorker Payload Value T.Ready(T.receipts Payload Value worker++[(index,value)]))=
 O.weight Payload Value key worker+0)by(rewrite Nat.add_0_r;apply(O.compute Payload Value key worker index item value Phase)).
 pose proof(O.replace_add Payload Value key ws w worker _ 0 At Weight)as Update.
 unfold O.total in Update;rewrite Update,Nat.add_0_r;apply Covered;exact Inside.
Qed.
End Tasks.
End SourceDependencyFineCoverage.
Print Assumptions SourceDependencyFineCoverage.claimed.
