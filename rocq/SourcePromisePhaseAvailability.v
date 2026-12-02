(** An actor can have an in-flight resolver only at the key named by its
    actual Active worker phase. All other cells remain available to it.
    This is preserved by every primitive worker interleaving. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseFinePhase SourcePromiseProtocol
 SourcePromiseReady SourcePromiseResolverProgress SourceDeferredPromiseLookup ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromisePhaseAvailability.
Module P:=SourcePromiseProtocol.
Module W:=SourcePromiseFinePhase.
Definition Slot:=SourceDeferredPromiseLookup.Slot.
Definition quiet(phase:W.Phase)key:=match phase with W.Active current _=>key<>current|_=>True end.
Definition Safe owner states phase:=forall key cell,nth_error states key=Some cell->quiet phase key->
 SourcePromiseResolverProgress.Available Slot owner cell.
Lemma changed owner states phase key old next:
 nth_error states key=Some old->Safe owner states phase->
 (quiet phase key->SourcePromiseResolverProgress.Available Slot owner next)->
 Safe owner(ExportRoundsSet.set(P.State Slot)states key next)phase.
Proof.
 intros At Before New index cell Found Quiet;rewrite ExportRoundsSet.lookup in Found.
 destruct(index=?key)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst index;destruct(key<?length states);[injection Found as <-;apply New;exact Quiet|discriminate].
 - exact(Before index cell Found Quiet).
Qed.
Lemma same_thread owner states phase key old next:
 nth_error states key=Some old->P.threads Slot next owner=P.threads Slot old owner->Safe owner states phase->
 Safe owner(ExportRoundsSet.set(P.State Slot)states key next)phase.
Proof.
 intros At Thread Before;apply changed with(old:=old);[exact At|exact Before|].
 intro Quiet;unfold SourcePromiseResolverProgress.Available;rewrite Thread;exact(Before key old At Quiet).
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem own owner states before out after:
 W.Step mode fuel pins ds hash parts owner states before out after->Safe owner states before->Safe owner out after.
Proof.
 intro Run;destruct Run;intro Before;try exact Before.
 - apply changed with(old:=before).
   + exact H.
   + intros index cell At Quiet;exact(Before index cell At I).
   + intro Quiet;exfalso;exact(Quiet eq_refl).
 - apply changed with(old:=before);[exact H|exact Before|intro Quiet;exfalso;exact(Quiet eq_refl)].
 - intros index value At Quiet;destruct(Nat.eq_dec index key)as[->|Different].
   + assert(Equal:Some value=Some cell)by(exact(eq_trans(eq_sym At)H));injection Equal as ->;right;exact H0.
   + exact(Before index value At Different).
Qed.
Theorem foreign owner actor states before out after phase:owner<>actor->
 W.Step mode fuel pins ds hash parts actor states before out after->Safe owner states phase->Safe owner out phase.
Proof.
 intros Different Run Before;destruct Run;try exact Before.
 - eapply same_thread;[exact H|exact(SourcePromiseReady.invoke_frame Slot before actor _ after H0 owner Different)|exact Before].
 - eapply same_thread;[exact H|exact(SourcePromiseReady.tick_frame Slot before actor after event H0 owner Different)|exact Before].
Qed.
End Program.
Theorem all_available owner states phase:
 (forall key,quiet phase key)->Safe owner states phase->Forall(SourcePromiseResolverProgress.Available Slot owner)states.
Proof.
 intros Quiet SafeBefore;apply Forall_forall;intros cell Member;apply In_nth_error in Member;destruct Member as[key At];exact(SafeBefore key cell At(Quiet key)).
Qed.
Theorem idle owner states:Safe owner states W.Idle->Forall(SourcePromiseResolverProgress.Available Slot owner)states.
Proof. apply all_available;intro;exact I. Qed.
End SourcePromisePhaseAvailability.
Print Assumptions SourcePromisePhaseAvailability.own.
Print Assumptions SourcePromisePhaseAvailability.foreign.
