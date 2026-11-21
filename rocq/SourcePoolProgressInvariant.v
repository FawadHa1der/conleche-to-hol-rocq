(** The concrete protected increment returns the next count. Holding the
    mutex through the write makes successful progress counts strictly
    increasing, including when an earlier worker releases after an error. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourcePoolProgressCounter SourceRefCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolProgressInvariant.
Import SourcePoolProgressCounter.
Theorem initial:Good initial.
Proof. split;[apply R.initial_good|split;[apply F.initial_quiet|split;[reflexivity|exact I]]]. Qed.
Lemma increment_result w s ref n:Good s->A.run w increment(cell s)=Some(ref,n)->
 n=S(count s) /\ R.Good n ref /\ F.AllQuiet ref.
Proof.
 intros[Valid[Quiet _]]Run.
 destruct(F.completes w increment(count s)(cell s)Valid Quiet)
 as[next[value[Call[Value[GoodNext[QuietNext _]]]]]].
 rewrite Run in Call;injection Call as Eref Evalue;rewrite Eref,Evalue.
 cbn[SourceRefCalls.answer increment fst snd]in Value,GoodNext.
 rewrite Value;split;[reflexivity|split;assumption].
Qed.
Theorem step_good action s out event:Good s->step action s=Some(out,event)->Good out.
Proof.
 intros GoodS Run;pose proof GoodS as[Valid[Quiet[Bound Phase]]].
 unfold step in Run;destruct action;destruct(phase s);try discriminate.
 - inversion Run;subst;split;[exact Valid|split;[exact Quiet|split;[exact Bound|exact I]]].
 - destruct(w=?w0);[|discriminate].
   destruct(A.run w increment(cell s))as[[ref n]|]eqn:Inc;[|discriminate].
   destruct(increment_result w s ref n GoodS Inc)as[Next[Ref QuietRef]].
   inversion Run;subst;split;[exact Ref|split;[exact QuietRef|]].
   cbn[count lastLine phase];split;[lia|split;[reflexivity|lia]].
 - destruct(w=?w0);[|discriminate];inversion Run;subst;destruct Phase as[Equal Strict].
   split;[exact Valid|split;[exact Quiet|]];cbn[count lastLine phase];split;[lia|split;[exact Equal|reflexivity]].
 - destruct(w=?w0);[|discriminate];inversion Run;subst;split;[exact Valid|split;[exact Quiet|split;[exact Bound|exact I]]].
 - destruct(w=?w0);[|discriminate];inversion Run;subst;split;[exact Valid|split;[exact Quiet|split;[exact Bound|exact I]]].
 - destruct(w=?w0);[|discriminate];inversion Run;subst;split;[exact Valid|split;[exact Quiet|split;[exact Bound|exact I]]].
Qed.
Theorem step_last action s out event:step action s=Some(out,event)->
 lastLine out=match event with Line _ n=>n|_=>lastLine s end.
Proof.
 unfold step;destruct action;destruct(phase s);intro Run;try discriminate.
 all:repeat match type of Run with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn in Run end;
 try discriminate;inversion Run;reflexivity.
Qed.
Theorem line_increases action s out w n:Good s->step action s=Some(out,Line w n)->lastLine s<n.
Proof.
 intros[Valid[Quiet[Bound Phase]]]Run;unfold step in Run;destruct action;destruct(phase s);try discriminate.
 all:repeat match type of Run with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn in Run end;
 try discriminate;inversion Run;subst;exact(proj2 Phase).
Qed.
Fixpoint Increasing previous events:=match events with
 |[]=>True|Line _ n::rest=>previous<n /\ Increasing n rest|_::rest=>Increasing previous rest end.
Theorem runs s events out:Runs s events out->Good s->Good out /\ Increasing(lastLine s)events.
Proof.
 intro Run;induction Run;intro GoodS;[split;[exact GoodS|exact I]|].
 pose proof(step_good action s mid event GoodS H)as GoodMid.
 destruct(IHRun GoodMid)as[GoodOut Ordered];split;[exact GoodOut|].
 pose proof(step_last action s mid event H)as Last.
 destruct event;cbn[Increasing];rewrite Last in Ordered;try exact Ordered.
 split;[exact(line_increases action s mid w n GoodS H)|exact Ordered].
Qed.
End SourcePoolProgressInvariant.
Print Assumptions SourcePoolProgressInvariant.increment_result.
Print Assumptions SourcePoolProgressInvariant.runs.
