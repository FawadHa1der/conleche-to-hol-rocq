(** The release-loop index at invocation time. The index is ghost
    bookkeeping for the next unissued array element, so an in-flight
    decrement already occupies its slot. No counter value, returned
    readiness or serialized-call premise is used to prove uniqueness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceSchedulerReleaseLedger SourceSchedulerReleaseTraversal
 SourceSchedulerReleaseGraph SourceArrayReadRange ExportRoundsSet SourceDependencyGraph
 SourceInstallDependencyCounts SourceSchedulerTargetTokens.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerIssueLedger.
Module L:=SourceSchedulerReleaseLedger.
Module T:=SourceSchedulerReleaseTraversal.
Module R:=SourceArrayReadRange.
Module A:=ExportRoundsSet.
Module G:=SourceDependencyGraph.
Module D:=SourceInstallDependencyCounts.
Module E:=SourceSchedulerTargetTokens.
Definition issue parent frames:=match nth_error frames parent with
 |None=>None|Some frame=>match nth_error(T.dependencies frame)(T.position frame)with
   |None=>None|Some key=>Some(A.set T.Frame frames parent
    (T.mkFrame(T.dependencies frame)(S(T.position frame))(T.newly frame)),key)end end.
Theorem recorded ledger frames parent frame next key:
 L.Valid ledger frames->nth_error frames parent=Some frame->
 T.dependencies next=T.dependencies frame->T.position next=S(T.position frame)->
 nth_error(T.dependencies frame)(T.position frame)=Some key->
 L.Valid((parent,key)::ledger)(A.set T.Frame frames parent next).
Proof.
 intros[Unique[Rows CoveredBefore]]At Source Position Read.
 assert(RowUnique:NoDup(T.dependencies frame)).
 {rewrite Forall_forall in Rows;apply Rows;apply nth_error_In with(n:=parent);exact At. }
 split.
 - constructor;[|exact Unique];intro Member.
   destruct(CoveredBefore parent key Member)as[old[OldAt Prior]];rewrite At in OldAt;injection OldAt as Equal;subst old.
   exact(R.prefix_fresh nat(T.dependencies frame)RowUnique(T.position frame)key Read Prior).
 - split.
   + apply L.updated;[exact Rows|rewrite Source;exact RowUnique].
   + intros index value[Pair|Member].
     * injection Pair as Parent Key;subst index value;exists next;split;[eapply L.read_same;exact At|].
       rewrite Source,Position;apply R.prefix_read;exact Read.
     * destruct(CoveredBefore index value Member)as[old[OldAt Prior]].
       destruct(Nat.eq_dec index parent)as[->|Different].
       -- rewrite At in OldAt;injection OldAt as Equal;subst old;exists next;split;[eapply L.read_same;exact At|].
          rewrite Source,Position;eapply R.prefix_grows;exact Prior.
       -- exists old;rewrite L.other by exact Different;split;assumption.
Qed.
Theorem one ledger frames parent next key:L.Valid ledger frames->issue parent frames=Some(next,key)->
 L.Valid((parent,key)::ledger)next /\ L.sources next=L.sources frames.
Proof.
 intros Before Run;unfold issue in Run;destruct(nth_error frames parent)as[frame|]eqn:At;[|discriminate].
 destruct(nth_error(T.dependencies frame)(T.position frame))as[value|]eqn:Read;[|discriminate].
 injection Run as Next Key;subst next value;split.
 - eapply recorded;[exact Before|exact At|reflexivity|reflexivity|exact Read].
 - eapply L.replaced_sources;[exact At|reflexivity].
Qed.
Inductive Runs:list T.Frame->list(nat*nat)->list T.Frame->list(nat*nat)->Prop:=
 |done:forall frames ledger,Runs frames ledger frames ledger
 |more:forall frames ledger parent key next out last,issue parent frames=Some(next,key)->
   Runs next((parent,key)::ledger)out last->Runs frames ledger out last.
Theorem preserved frames ledger out last:Runs frames ledger out last->L.Valid ledger frames->
 L.Valid last out /\ L.sources out=L.sources frames.
Proof.
 intro Run;induction Run as[frames ledger|frames ledger parent key next out last First Rest IH];intro Before.
 - split;[exact Before|reflexivity].
 - destruct(one ledger frames parent next key Before First)as[Mid Sources].
   destruct(IH Mid)as[Final Tail];split;[exact Final|rewrite Tail;exact Sources].
Qed.
Theorem source hash base gate ds jobs frames ledger:
 Runs(L.initial(G.run hash base gate ds jobs))[]frames ledger->
 NoDup ledger /\ forall parent key,In(parent,key)ledger->key<length ds /\ In parent(D.dependencies hash base gate ds key).
Proof.
 intro Run;destruct(preserved _ _ _ _ Run(SourceSchedulerReleaseGraph.initialized hash base gate ds jobs))
 as[[Unique[Rows Covered]]Sources];split;[exact Unique|].
 rewrite L.initial_sources in Sources;intros parent key Member;destruct(Covered parent key Member)as[frame[At Prefix]].
 assert(Lookup:nth_error(G.run hash base gate ds jobs)parent=Some(T.dependencies frame)).
 {rewrite<-Sources;unfold L.sources;rewrite nth_error_map,At;reflexivity. }
 assert(Inside:parent<length ds).
 {rewrite<-(G.size hash base gate ds jobs);apply nth_error_Some;rewrite Lookup;discriminate. }
 destruct(G.source hash base gate ds jobs parent Inside)as[row[Read[RowUnique[Sorted[Later Members]]]]].
 rewrite Lookup in Read;injection Read as Equal;subst row;apply(proj1(Members key)).
 eapply R.prefix_included;exact Prefix.
Qed.
Theorem target hash base gate ds jobs frames ledger key:
 Runs(L.initial(G.run hash base gate ds jobs))[]frames ledger->
 NoDup(E.run key ledger) /\ incl(E.run key ledger)(D.dependencies hash base gate ds key).
Proof.
 intro Run;destruct(source hash base gate ds jobs frames ledger Run)as[Unique Members];split.
 - apply E.distinct;exact Unique.
 - intros parent Member;apply E.members in Member;exact(proj2(Members parent key Member)).
Qed.
End SourceSchedulerIssueLedger.
Print Assumptions SourceSchedulerIssueLedger.target.
