(** Recover a source call's actual command replies after embedding its
    return value into a common runtime result type. The embedding adds no
    reference instructions and does not prescribe any returned read value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceLiveCommands SourceLiveCommandHistory SourceLiveCommandReport.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveCommandBind.
Lemma store_inv T field index value next events(returned:T):
 SourceLiveCommandHistory.Runs T(SourceLiveCommands.Store field index value next)events(SourceLiveCommands.Return returned)->
 exists tail,events=SourceLiveCommandHistory.Write field index value::tail /\
 SourceLiveCommandHistory.Runs T next tail(SourceLiveCommands.Return returned).
Proof.
 intro Run;inversion Run;subst;match goal with S:SourceLiveCommandHistory.Step _ (SourceLiveCommands.Store _ _ _ _) _ _|-_=>inversion S;subst end;
 eexists;split;[reflexivity|eassumption].
Qed.
Theorem decompose A B(program:SourceLiveCommands.Program A):forall next events returned,
 SourceLiveCommandHistory.Runs B(SourceLiveCommands.bind A B program next)events(SourceLiveCommands.Return returned)->
 exists value prefix suffix,
 SourceLiveCommandHistory.Runs A program prefix(SourceLiveCommands.Return value) /\
 SourceLiveCommandHistory.Runs B(next value)suffix(SourceLiveCommands.Return returned) /\ events=prefix++suffix.
Proof.
 induction program as[value|field index continuation IH|field index continuation IH|field index value continuation IH];intros next events returned Run;cbn[SourceLiveCommands.bind]in Run.
 - exists value,[],events;split;[constructor|split;[exact Run|reflexivity]].
 - destruct(SourceLiveCommandReport.get_inv B field index _ events returned Run)as(answer & tail & Events & Tail).
   destruct(IH answer next tail returned Tail)as(value & prefix & suffix & First & Last & Joined).
   exists value,(SourceLiveCommandHistory.Read field index answer::prefix),suffix;split;[eapply SourceLiveCommandHistory.more;[constructor|exact First]|split;[exact Last|cbn[app];congruence]].
 - destruct(SourceLiveCommandReport.load_inv B field index _ events returned Run)as(answer & tail & Events & Tail).
   destruct(IH answer next tail returned Tail)as(value & prefix & suffix & First & Last & Joined).
   exists value,(SourceLiveCommandHistory.Read field index(Some answer)::prefix),suffix;split;[eapply SourceLiveCommandHistory.more;[constructor|exact First]|split;[exact Last|cbn[app];congruence]].
 - destruct(store_inv B field index value _ events returned Run)as(tail & Events & Tail).
   destruct(IH next tail returned Tail)as(result & prefix & suffix & First & Last & Joined).
   exists result,(SourceLiveCommandHistory.Write field index value::prefix),suffix;split;[eapply SourceLiveCommandHistory.more;[constructor|exact First]|split;[exact Last|cbn[app];congruence]].
Qed.
Theorem mapped A B(program:SourceLiveCommands.Program A)(tag:A->B)events returned:
 SourceLiveCommandHistory.Runs B(SourceLiveCommands.bind A B program(fun value=>SourceLiveCommands.Return(tag value)))events(SourceLiveCommands.Return returned)->
 exists value,SourceLiveCommandHistory.Runs A program events(SourceLiveCommands.Return value) /\ returned=tag value.
Proof.
 intro Run;destruct(decompose A B program _ events returned Run)as(value & prefix & suffix & First & Last & Joined).
 destruct(SourceLiveCommandReport.returned B(tag value)suffix returned Last)as[Empty Equal];subst suffix;rewrite app_nil_r in Joined;subst events;exists value;split;assumption.
Qed.
End SourceLiveCommandBind.
Print Assumptions SourceLiveCommandBind.mapped.
