(** Conservation of invocation labels through overlapping reference calls.
    Distinctness is required only of the issued source labels; it is not
    an executable guard and is not assumed of completed calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceSchedulerLabelledRef SourceSchedulerLabelTracking
 SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerCountHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerLabelAccounting.
Module L:=SourceSchedulerLabelledRef.
Module T:=SourceSchedulerLabelTracking.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceSchedulerCountHistory.
Definition Account(issued retired:list nat)(pending:nat->option nat):=
 NoDup retired /\ incl retired issued /\ forall owner token,pending owner=Some token->
 In token issued /\ ~In token retired /\ forall other,pending other=Some token->other=owner.
Definition Valid s:=T.Valid s /\ Account(L.issued s)(L.retired s)(L.pending s).
Theorem started issued retired pending owner label:
 Account issued retired pending->NoDup(label::issued)->pending owner=None->
 Account(label::issued)retired(L.replace pending owner(Some label)).
Proof.
 intros[Unique[Included Active]]Issued Empty;inversion Issued as[|h hs Fresh Old];subst h hs.
 split;[exact Unique|split;[intros value Member;right;apply Included;exact Member|]].
 intros who token At;destruct(Nat.eq_dec who owner)as[->|Different].
 - rewrite L.same in At;injection At as Equal;subst token;split;[left;reflexivity|split].
   + intro Member;apply Fresh,Included;exact Member.
   + intros other There;destruct(Nat.eq_dec other owner)as[->|Other];[reflexivity|].
     rewrite L.other in There by exact Other;destruct(Active other label There)as[Member _];contradiction.
 - rewrite L.other in At by exact Different;destruct(Active who token At)as[Member[Unused Sole]].
   split;[right;exact Member|split;[exact Unused|]].
   intros other There;destruct(Nat.eq_dec other owner)as[->|Other].
   + rewrite L.same in There;injection There as Equal;subst token;contradiction.
   + rewrite L.other in There by exact Other;apply Sole;exact There.
Qed.
Theorem cleared issued retired pending owner:
 Account issued retired pending->Account issued retired(L.replace pending owner None).
Proof.
 intros[Unique[Included Active]];split;[exact Unique|split;[exact Included|]].
 intros who token At;destruct(Nat.eq_dec who owner)as[->|Different];[rewrite L.same in At;discriminate|].
 rewrite L.other in At by exact Different;destruct(Active who token At)as[Member[Unused Sole]].
 split;[exact Member|split;[exact Unused|]].
 intros other There;destruct(Nat.eq_dec other owner)as[->|Other];[rewrite L.same in There;discriminate|].
 rewrite L.other in There by exact Other;apply Sole;exact There.
Qed.
Theorem completed issued retired pending owner label:
 Account issued retired pending->pending owner=Some label->
 Account issued(label::retired)(L.replace pending owner None).
Proof.
 intros[Unique[Included Active]]At;destruct(Active owner label At)as[Member[Unused Sole]].
 split;[constructor;assumption|split].
 - intros value[Equal|Old];[subst value;exact Member|apply Included;exact Old].
 - intros who token There;destruct(Nat.eq_dec who owner)as[->|Different];[rewrite L.same in There;discriminate|].
   rewrite L.other in There by exact Different;destruct(Active who token There)as[TokenMember[TokenUnused TokenSole]].
   split;[exact TokenMember|split].
   + intros[Equal|Old];[subst token;apply Different;apply Sole;exact There|apply TokenUnused;exact Old].
   + intros other OtherAt;destruct(Nat.eq_dec other owner)as[->|Other];[rewrite L.same in OtherAt;discriminate|].
     rewrite L.other in OtherAt by exact Other;apply TokenSole;exact OtherAt.
Qed.
Theorem call_account s owner token out:Valid s->NoDup(L.issued out)->L.invoke owner token s=Some out->
 Valid out /\ length(L.retired out)=length(L.retired s).
Proof.
 intros[Tracked AccountBefore]Issued Run;destruct(T.invoked s owner token out Tracked Run)as[TrackOut Empty].
 unfold L.invoke in Run;destruct(H.invoke nat nat owner(L.request token)(L.reference s))as[raw|];[|discriminate].
 injection Run as Equal;subst out;split;[split;[exact TrackOut|]|reflexivity].
 unfold L.called;cbn[L.issued L.retired L.pending]in Issued|-*;destruct token as[label|].
 - apply started;[exact AccountBefore|exact Issued|exact Empty].
 - apply cleared;exact AccountBefore.
Qed.
Theorem tick_account s owner out event:Valid s->L.advance owner s=Some(out,event)->
 Valid out /\ length(L.retired out)=C.decrement event+length(L.retired s).
Proof.
 intros[Tracked AccountBefore]Run;pose proof(T.advanced s owner out event Tracked Run)as TrackOut.
 unfold L.advance in Run;destruct(P.tick owner(L.reference s))as[[raw ev]|]eqn:Tick;[|discriminate].
 injection Run as Equal Event;subst out event;destruct ev as[|who value|who old answer next|who old next];
 split;try(split;[exact TrackOut|exact AccountBefore]);try reflexivity.
 - split;[exact TrackOut|].
   destruct(T.modify_label s owner raw who old answer next Tracked Tick)as[label At].
   unfold L.released;cbn[L.issued L.retired L.pending];rewrite At;apply completed;[exact AccountBefore|exact At].
 - destruct(T.modify_label s owner raw who old answer next Tracked Tick)as[label At].
   unfold L.released;cbn[L.retired C.decrement];rewrite At;reflexivity.
Qed.
Theorem step s event out:Valid s->NoDup(L.issued out)->L.Step s event out->
 Valid out /\ length(L.retired out)=C.decrement event+length(L.retired s).
Proof.
 intros Before Issued Run;destruct Run as[s owner token out Call|s owner event out Tick].
 - exact(call_account _ _ _ _ Before Issued Call).
 - exact(tick_account _ _ _ _ Before Tick).
Qed.
Theorem preserved s events out:L.Runs s events out->Valid s->NoDup(L.issued out)->
 Valid out /\ length(L.retired out)=C.decrements events+length(L.retired s).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intros Before Issued.
 - split;[exact Before|reflexivity].
 - assert(MidIssued:NoDup(L.issued mid))by(exact(proj2(L.issued_run mid events out Rest)Issued)).
   destruct(step s event mid Before MidIssued First)as[Mid Length].
   destruct(IH Mid Issued)as[Last Tail];split;[exact Last|cbn[C.decrements];lia].
Qed.
Theorem initialized count events out:L.Runs(L.initial count)events out->NoDup(L.issued out)->
 Valid out /\ length(L.retired out)=C.decrements events.
Proof.
 intros Run Issued;assert(Before:Valid(L.initial count)).
 {split;[apply T.initialized|split;[constructor|split;[apply incl_refl|intros owner token At;discriminate]]]. }
 destruct(preserved _ _ _ Run Before Issued)as[After Length];split;[exact After|].
 change(length(L.retired out)=C.decrements events+0)in Length;lia.
Qed.
Theorem bound count events out:L.Runs(L.initial count)events out->NoDup(L.issued out)->
 C.decrements events<=length(L.issued out).
Proof.
 intros Run Issued;destruct(initialized count events out Run Issued)as[[Tracked[Unique[Included Active]]]Length].
 rewrite<-Length;apply NoDup_incl_length;assumption.
Qed.
End SourceSchedulerLabelAccounting.
Print Assumptions SourceSchedulerLabelAccounting.bound.
