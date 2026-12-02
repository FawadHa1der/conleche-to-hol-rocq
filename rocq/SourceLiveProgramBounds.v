(** Only source Load requires an in-bounds slot; optional Get and Store
    retain their missing-entry branches. The literal begin/idle/report
    programs meet these bounds for their actual current-array length. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceLiveCommands SourcePoolLive.
Unset Implicit Arguments.
Module SourceLiveProgramBounds.
Definition size (current starts:nat) field:=match field with SourceLiveCommands.Current=>current|SourceLiveCommands.Start=>starts end.
Fixpoint Bounded T current starts(program:SourceLiveCommands.Program T):Prop:=match program with
 |SourceLiveCommands.Return _=>True
 |SourceLiveCommands.Get field index next=>forall answer,Bounded T current starts(next answer)
 |SourceLiveCommands.Load field index next=>index<size current starts field /\ forall answer,Bounded T current starts(next answer)
 |SourceLiveCommands.Store field index value next=>Bounded T current starts next end.
Theorem bind A B program next current starts:
 Bounded A current starts program->(forall value,Bounded B current starts(next value))->
 Bounded B current starts(SourceLiveCommands.bind A B program next).
Proof.
 induction program;cbn[Bounded SourceLiveCommands.bind];intros First Last.
 - apply Last.
 - intro answer;apply H;[apply First|exact Last].
 - destruct First as[Inside Following];split;[exact Inside|intro answer;apply H;[apply Following|exact Last]].
 - apply IHprogram;assumption.
Qed.
Theorem begin current starts worker key time:Bounded unit current starts(SourceLiveCommands.begin worker key time).
Proof. exact I. Qed.
Theorem idle current starts worker:Bounded unit current starts(SourceLiveCommands.idle worker).
Proof. exact I. Qed.
Theorem report_loop current starts now remaining:forall index summary,index+remaining<=current->
 Bounded SourcePoolLive.Summary current starts(SourceLiveCommands.reportLoop now remaining index summary).
Proof.
 induction remaining;intros index summary Bound;cbn[SourceLiveCommands.reportLoop Bounded size];[exact I|].
 split;[lia|intro answer;destruct answer;cbn[Bounded];[apply IHremaining;lia|intro start;apply IHremaining;lia]].
Qed.
Theorem report current starts now label:
 Bounded(list nat)current starts(SourceLiveCommands.report now current label).
Proof. unfold SourceLiveCommands.report;apply bind;[apply report_loop;lia|intro summary;exact I]. Qed.
End SourceLiveProgramBounds.
Print Assumptions SourceLiveProgramBounds.report.
