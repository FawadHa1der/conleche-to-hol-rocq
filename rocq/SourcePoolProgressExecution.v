(** Actual protected counter invocation and unconditional owned release.
    The returned completed count and reference history are constructed from
    the concrete Ref protocol rather than supplied as observations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePoolProgressCounter SourcePoolProgressInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolProgressExecution.
Import SourcePoolProgressCounter.
Module I:=SourcePoolProgressInvariant.
Theorem enter w s:Good s->phase s=Unlocked->exists locked counted events,
 step(Acquire w)s=Some(locked,Acquired w) /\
 step(Bump w)locked=Some(counted,Completed w(S(count s))) /\
 phase counted=Counted w(S(count s)) /\ count counted=S(count s) /\ Good counted /\
 H.Runs(cell s)events(cell counted).
Proof.
 intros GoodS UnlockedS;pose proof GoodS as[Ref[Quiet _]].
 destruct(F.completes w increment(count s)(cell s)Ref Quiet)
 as[ref[n[Call[Value[GoodRef[QuietRef _]]]]]].
 cbn[SourceRefCalls.SourceRefCalls.answer increment fst snd]in Value;subst n.
 set(locked:=mkState(count s)(cell s)(Locked w)(lastLine s)).
 set(counted:=mkState(S(count s))ref(Counted w(S(count s)))(lastLine s)).
 assert(AcquiredStep:step(Acquire w)s=Some(locked,Acquired w))by(unfold step;rewrite UnlockedS;reflexivity).
 assert(Bumped:step(Bump w)locked=Some(counted,Completed w(S(count s)))).
 {unfold step,locked;cbn[phase cell];rewrite Nat.eqb_refl,Call;reflexivity. }
 destruct(A.history _ _ _ _ _ Call)as[events Trace].
 exists locked,counted,events;split;[exact AcquiredStep|split;[exact Bumped|split;[reflexivity|split;[reflexivity|split]]]].
 - exact(I.step_good _ _ _ _ (I.step_good _ _ _ _ GoodS AcquiredStep)Bumped).
 - exact Trace.
Qed.
Theorem release w n s:Good s->(phase s=Counted w n \/ phase s=Written w n)->
 exists out,step(Release w)s=Some(out,Released w) /\ Good out /\
 phase out=Unlocked /\ count out=count s /\ cell out=cell s.
Proof.
 intros GoodS Owned;set(out:=mkState(count s)(cell s)Unlocked(lastLine s)).
 assert(ReleasedStep:step(Release w)s=Some(out,Released w)).
 {unfold step;destruct Owned as[CountedS|WrittenS];rewrite CountedS||rewrite WrittenS;rewrite Nat.eqb_refl;reflexivity. }
 exists out;split;[exact ReleasedStep|split;[exact(I.step_good _ _ _ _ GoodS ReleasedStep)|repeat split;reflexivity]].
Qed.
End SourcePoolProgressExecution.
Print Assumptions SourcePoolProgressExecution.enter.
Print Assumptions SourcePoolProgressExecution.release.
