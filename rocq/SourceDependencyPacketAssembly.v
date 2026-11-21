(** parInstall's exact fineRes fold: absent entries are skipped; present
    count/state arrays are concatenated and their edge arrays pushed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerCountCalls SourceTypedRefProtocol
 SourceInstallRecordState SourceDependencyGroups.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyPacketAssembly.
Module P:=SourceTypedRefProtocol.
Section Payload.
Context(A:Type).
Definition Counts:=list SourceSchedulerCountCalls.Ref.
Definition States:=list(P.State(SourceInstallRecordState.RecordState A)bool).
Definition Edges:=list(list SourceDependencyGroups.Group).
Definition Packet:=(Counts*States*Edges)%type.
Definition Output:=(Counts*States*list Edges)%type.
Definition step(out:Output)(packet:option Packet):Output:=match packet with
 |None=>out|Some((counts,states),edges)=>(fst(fst out)++counts,snd(fst out)++states,snd out++[edges])end.
Definition loop packets out:=fold_left step packets out.
Definition run packets:=loop packets([],[],[]).
Definition projected(packets:list Packet):Output:=
 (concat(map(fun p=>fst(fst p))packets),concat(map(fun p=>snd(fst p))packets),map snd packets).
Lemma present packets:forall out,loop(map Some packets)out=
 (fst(fst out)++fst(fst(projected packets)),snd(fst out)++snd(fst(projected packets)),snd out++snd(projected packets)).
Proof.
 induction packets as[|[[counts states]edges]rest IH];intros[[oldCounts oldStates]oldEdges].
 - cbn[loop fold_left map projected concat fst snd];rewrite !app_nil_r;reflexivity.
 - change(loop(map Some rest)(step((oldCounts,oldStates),oldEdges)(Some((counts,states),edges)))=
   (oldCounts++fst(fst(projected(((counts,states),edges)::rest))),oldStates++snd(fst(projected(((counts,states),edges)::rest))),oldEdges++snd(projected(((counts,states),edges)::rest)))).
   rewrite IH;cbn[step projected map concat fst snd];rewrite<- !app_assoc;reflexivity.
Qed.
Theorem exact packets:run(map Some packets)=projected packets.
Proof. unfold run;rewrite present;destruct(projected packets)as[[counts states]edges];reflexivity. Qed.
End Payload.
End SourceDependencyPacketAssembly.
Print Assumptions SourceDependencyPacketAssembly.exact.
