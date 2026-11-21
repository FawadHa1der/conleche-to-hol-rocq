(** Actual overlapping decrement invocations obtain distinct labels from
    the call-site projection, not from a counter-positivity premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceSchedulerCallsiteState SourceSchedulerLabelledRef
 SourceSchedulerIssueLedger SourceSchedulerReleaseLedger SourceDependencyGraph
 SourceInstallDependencyCounts SourceSchedulerDependencyTokens SourceSchedulerOverlappingTokens
 SourceSchedulerCountHistory SourceSchedulerCountReplies.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCallsiteInvariant.
Module S:=SourceSchedulerCallsiteState.
Module L:=SourceSchedulerLabelledRef.
Module I:=SourceSchedulerIssueLedger.
Module W:=SourceSchedulerReleaseLedger.
Module G:=SourceDependencyGraph.
Module D:=SourceInstallDependencyCounts.
Module T:=SourceSchedulerDependencyTokens.
Module O:=SourceSchedulerOverlappingTokens.
Module C:=SourceSchedulerCountHistory.
Module R:=SourceSchedulerCountReplies.
Definition Valid hash base gate ds jobs target s:=
 I.Runs(W.initial(G.run hash base gate ds jobs))[](S.frames s)(S.ledger s) /\
 NoDup(L.issued(S.counter s)) /\ forall token,In token(L.issued(S.counter s))<->
 (token=target /\ S.cursor s=true) \/ In(token,target)(S.ledger s).
Lemma earlier hash base gate ds target parent:In parent(D.dependencies hash base gate ds target)->parent<>target.
Proof.
 intro Member;pose proof(D.earlier hash base gate ds target)as All;rewrite Forall_forall in All;
 pose proof(All parent Member);lia.
Qed.
Theorem one hash base gate ds jobs target s event out:Valid hash base gate ds jobs target s->
 S.Step target s event out->Valid hash base gate ds jobs target out.
Proof.
 intros[Walk[Unique Members]]Run;pose proof(S.issue_step(G.run hash base gate ds jobs)target s event out Walk Run)as NextWalk.
 split;[exact NextWalk|];destruct Run as[s owner parent next raw Issue Call|s parent next key Different Issue|
 s owner raw Cursor Call|s owner raw Call|s owner raw ev Tick];cbn[S.releaseResult S.counter S.cursor S.ledger]in NextWalk|-*.
 - pose proof(S.issued_call _ _ _ _ Call)as Issued;rewrite Issued;cbn.
   destruct(I.source hash base gate ds jobs next((parent,target)::S.ledger s)NextWalk)as[Pairs Source].
   inversion Pairs as[|pair pairs Fresh PairUnique];subst pair pairs.
   assert(NotSelf:parent<>target)by(eapply earlier;exact(proj2(Source parent target(or_introl eq_refl)))).
   split.
   + constructor;[|exact Unique];intro Old;apply Members in Old;destruct Old as[[Equal _]|Pair];[contradiction|exact(Fresh Pair)].
   + intro token;rewrite Members;cbn[In];intuition congruence.
 - split;[exact Unique|intro token;rewrite Members;cbn[In];intuition congruence].
 - rewrite(S.issued_call _ _ _ _ Call);cbn;split.
   + constructor;[|exact Unique];intro Old;apply Members in Old;destruct Old as[[_ Passed]|Pair].
     * rewrite Cursor in Passed;discriminate.
     * destruct(I.source hash base gate ds jobs(S.frames s)(S.ledger s)Walk)as[Pairs Source].
       exact(earlier hash base gate ds target target(proj2(Source target target Pair))eq_refl).
   + intro token;rewrite Members,Cursor;cbn[In];intuition congruence.
 - rewrite(S.issued_call _ _ _ _ Call);split;assumption.
 - rewrite(S.issued_tick _ _ _ _ Tick);split;assumption.
Qed.
Theorem preserved hash base gate ds jobs target s events out:S.Runs target s events out->
 Valid hash base gate ds jobs target s->Valid hash base gate ds jobs target out.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intro Before;[exact Before|].
 apply IH;eapply one;eassumption.
Qed.
Theorem initialized hash base gate ds jobs target:
 Valid hash base gate ds jobs target(S.initial(G.run hash base gate ds jobs)(D.value hash base gate ds target)).
Proof.
 split;[constructor|split;[constructor|intro token;cbn[S.initial S.counter S.cursor S.ledger L.initial L.issued In];intuition discriminate]].
Qed.
Theorem tokens hash base gate ds jobs target s:Valid hash base gate ds jobs target s->
 NoDup(L.issued(S.counter s)) /\ incl(L.issued(S.counter s))(T.initial hash base gate ds target).
Proof.
 intros[Walk[Unique Members]];split;[exact Unique|intros token Member;apply Members in Member].
 destruct Member as[[Equal Passed]|Pair];unfold T.initial;[left;congruence|right].
 destruct(I.source hash base gate ds jobs(S.frames s)(S.ledger s)Walk)as[Pairs Source].
 exact(proj2(Source token target Pair)).
Qed.
Theorem once hash base gate ds jobs target events out first second:
 S.Runs target(S.initial(G.run hash base gate ds jobs)(D.value hash base gate ds target))events out->
 first<C.decrements events->second<C.decrements events->
 nth_error(R.answers events)first=Some true->nth_error(R.answers events)second=Some true->first=second.
Proof.
 intros Run First Second FirstRead SecondRead.
 pose proof(preserved hash base gate ds jobs target _ _ _ Run(initialized hash base gate ds jobs target))as After.
 destruct(tokens hash base gate ds jobs target out After)as[Unique Included].
 pose proof(S.projection target _ _ _ Run)as Trace;cbn[S.initial S.counter]in Trace.
 rewrite<-(T.initial_size hash base gate ds target)in Trace.
 exact(O.once(T.initial hash base gate ds target)events(S.counter out)first second Trace Unique Included First Second FirstRead SecondRead).
Qed.
End SourceSchedulerCallsiteInvariant.
Print Assumptions SourceSchedulerCallsiteInvariant.once.
