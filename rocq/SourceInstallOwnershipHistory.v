(** Arbitrary interleavings of claim-controller actions cannot complete
    the same record twice. The release ledger is reverse chronological;
    its uniqueness is established from source claim ownership. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallClaimOwnership.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallOwnershipHistory.
Module O:=SourceInstallClaimOwnership.
Section Payload.
Context(V:Type).
Inductive Action:=Claim(owner key:nat)|Finish(owner:nat)(value:V).
Definition step action state:=match action with
 |Claim owner key=>match O.claim V owner key state with
   |None=>None|Some(out,_)=>Some(out,None)end
 |Finish owner q=>match O.finish V owner q state with
   |None=>None|Some(out,key)=>Some(out,Some key)end end.
Definition record(event:option nat)history:=match event with None=>history|Some key=>key::history end.
Inductive Runs:O.State V->list nat->O.State V->list nat->Prop:=
 |refl:forall state history,Runs state history state history
 |more:forall state history action mid event out final,
   step action state=Some(mid,event)->Runs mid(record event history)out final->Runs state history out final.
Theorem one action state history out event:O.Valid V history state->step action state=Some(out,event)->
 O.Valid V(record event history)out.
Proof.
 intros Good Run;destruct action as[owner key|owner q];cbn[step]in Run.
 - destruct(O.claim V owner key state)as[[next answer]|]eqn:Call;[|discriminate].
   injection Run as Out Event;subst out event;eapply O.claimed;[exact Good|exact Call].
 - destruct(O.finish V owner q state)as[[next key]|]eqn:Call;[|discriminate].
   injection Run as Out Event;subst out event;eapply O.finished;[exact Good|exact Call].
Qed.
Theorem preserved state history out final:Runs state history out final->O.Valid V history state->O.Valid V final out.
Proof.
 intro Trace;induction Trace as[state history|state history action mid event out final First Rest IH];intro Good;[exact Good|].
 apply IH;eapply one;eassumption.
Qed.
Theorem initialized n out final:Runs(O.initial V n)[]out final->NoDup final.
Proof. intro Trace;exact(proj1(preserved _ _ _ _ Trace(O.initialized V n))). Qed.
End Payload.
End SourceInstallOwnershipHistory.
Print Assumptions SourceInstallOwnershipHistory.initialized.
