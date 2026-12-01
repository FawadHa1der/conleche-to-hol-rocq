(** Concrete record commands for the combined scheduler/worker run.
    Only the reached worker packet may be supplied to set(done q). *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineGlobalExecution SourcePromiseFinePhase
 SourceInstallPublicationControl SourceTypedRefProtocol ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseFineRecordAction.
Module W:=SourcePromiseFinePhase.
Module G:=SourcePromiseFineGlobalExecution.
Module R:=SourceInstallPublicationControl.
Inductive Action:=Read(owner:nat)|Claim(owner:nat)|Publish(owner:nat)(packet:W.Packet)|Tick(owner:nat).
Definition run action cell:=match action with
 |Read owner=>option_map(fun out=>(out,SourceTypedRefProtocol.Silent))(R.get W.Packet owner cell)
 |Claim owner=>option_map(fun out=>(out,SourceTypedRefProtocol.Silent))(R.take W.Packet owner cell)
 |Publish owner packet=>option_map(fun out=>(out,SourceTypedRefProtocol.Silent))(R.publish W.Packet owner packet cell)
 |Tick owner=>R.advance W.Packet owner cell end.
Definition Allowed workers key action:=match action with
 |Publish owner packet=>workers owner=W.Ready key packet|_=>True end.
Definition after workers action:=match action with
 |Publish owner _=>G.replace workers owner W.Idle|_=>workers end.
Theorem actual action cell out event:run action cell=Some(out,event)->R.Step W.Packet cell event out.
Proof.
 destruct action;cbn[run].
 - destruct(R.get W.Packet owner cell)eqn:Call;[|discriminate];intro Result;injection Result as <- <-;eapply R.read;exact Call.
 - destruct(R.take W.Packet owner cell)eqn:Call;[|discriminate];intro Result;injection Result as <- <-;eapply R.claim;exact Call.
 - destruct(R.publish W.Packet owner packet cell)eqn:Call;[|discriminate];intro Result;injection Result as <- <-;eapply R.write;exact Call.
 - intro Call;eapply R.tick;exact Call.
Qed.
Theorem global mode fuel pins ds hash parts s key cell action out event:
 nth_error(G.records s)key=Some cell->Allowed(G.workers s)key action->run action cell=Some(out,event)->
 G.Step mode fuel pins ds hash parts s(G.state(G.promises s)(after(G.workers s)action)
 (ExportRoundsSet.set(R.State W.Packet)(G.records s)key out)).
Proof.
 intros At Ready;destruct action;cbn[run after]in *.
 - destruct(R.get W.Packet owner cell)eqn:Call;[|discriminate];intro Result;injection Result as <- <-;eapply G.read;[exact At|exact Call].
 - destruct(R.take W.Packet owner cell)eqn:Call;[|discriminate];intro Result;injection Result as <- <-;eapply G.claim;[exact At|exact Call].
 - destruct(R.publish W.Packet owner packet cell)eqn:Call;[|discriminate];intro Result;injection Result as <- <-;eapply G.publish;[exact At|exact Ready|exact Call].
 - intro Call;eapply G.tick;[exact At|exact Call].
Qed.
End SourcePromiseFineRecordAction.
