(** Interleaved release frames consume each (parent, dependent) pair at
    most once. The ledger is proof bookkeeping: no extra check is added
    to the executed indexed dependency walk or decrement callback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceSchedulerReleaseTraversal SourceArrayReadRange
 SourceSchedulerCountCalls ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseLedger.
Module T:=SourceSchedulerReleaseTraversal.
Module R:=SourceArrayReadRange.
Module Ref:=SourceSchedulerCountCalls.
Module A:=ExportRoundsSet.
Definition Covered(ledger:list(nat*nat))(frames:list T.Frame):=forall parent key,In(parent,key)ledger->
 exists frame,nth_error frames parent=Some frame /\ In key(firstn(T.position frame)(T.dependencies frame)).
Definition Valid ledger frames:=NoDup ledger /\ Forall(fun frame=>NoDup(T.dependencies frame))frames /\ Covered ledger frames.
Definition initial(rows:list(list nat)):=map T.initial rows.
Definition tick owner parent frames refs:=match nth_error frames parent with
 |None=>None|Some frame=>match T.tick owner refs frame with
   |None=>None|Some(after,next,event)=>Some(after,A.set T.Frame frames parent next,option_map(fun key=>(parent,key))event)end end.
Lemma read_same frames parent old next:nth_error frames parent=Some old->
 nth_error(A.set T.Frame frames parent next)parent=Some next.
Proof.
 intro At;rewrite A.lookup,Nat.eqb_refl.
 assert(Inside:(parent<?length frames)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Inside;reflexivity.
Qed.
Lemma other frames parent next index:index<>parent->
 nth_error(A.set T.Frame frames parent next)index=nth_error frames index.
Proof. intro Different;rewrite A.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma updated(P:T.Frame->Prop)frames:Forall P frames->forall parent next,P next->Forall P(A.set T.Frame frames parent next).
Proof.
 intro All;induction All;intros[|parent]next Good;cbn[A.set];constructor;assumption||apply IHAll;assumption.
Qed.
Theorem initialized rows:Forall(@NoDup nat)rows->Valid[](initial rows).
Proof.
 intro All;split;[constructor|split].
 - induction All;cbn[initial map];constructor;[exact H|exact IHAll].
 - intros parent key Member;contradiction.
Qed.
Theorem one owner parent frames refs after nextFrames key ledger:
 Valid ledger frames->tick owner parent frames refs=Some(after,nextFrames,Some(parent,key))->
 Valid((parent,key)::ledger)nextFrames.
Proof.
 intros[Unique[Rows CoveredBefore]]Run;unfold tick in Run.
 destruct(nth_error frames parent)as[frame|]eqn:At;[|discriminate].
 destruct(T.tick owner refs frame)as[[[actual next]event]|]eqn:Call;[|discriminate].
 destruct event as[value|];[|discriminate];cbn[option_map]in Run.
 injection Run as After Next Key;subst after nextFrames value.
 destruct(T.step_spec owner refs frame actual next key Call)as[Source[Position Read]].
 assert(RowUnique:NoDup(T.dependencies frame)).
 {rewrite Forall_forall in Rows;apply Rows;apply nth_error_In with(n:=parent);exact At. }
 split.
 - constructor;[|exact Unique];intro Member.
   destruct(CoveredBefore parent key Member)as[old[OldAt Prior]];rewrite At in OldAt;injection OldAt as Equal;subst old.
   exact(R.prefix_fresh nat(T.dependencies frame)RowUnique(T.position frame)key Read Prior).
 - split.
   + apply updated;[exact Rows|rewrite Source;exact RowUnique].
   + intros index value[Pair|Member].
     * injection Pair as Parent Key;subst index value;exists next;split;[eapply read_same;exact At|].
       rewrite Source,Position;apply R.prefix_read;exact Read.
     * destruct(CoveredBefore index value Member)as[old[OldAt Prior]].
       destruct(Nat.eq_dec index parent)as[->|Different].
       -- rewrite At in OldAt;injection OldAt as Equal;subst old;exists next;split;[eapply read_same;exact At|].
          rewrite Source,Position;eapply R.prefix_grows;exact Prior.
       -- exists old;rewrite other by exact Different;split;assumption.
Qed.
Inductive Runs:list T.Frame->list Ref.Ref->list(nat*nat)->list T.Frame->list Ref.Ref->list(nat*nat)->Prop:=
 |done:forall frames refs ledger,Runs frames refs ledger frames refs ledger
 |more:forall frames refs ledger owner parent after next key out final last,
   tick owner parent frames refs=Some(after,next,Some(parent,key))->
   Runs next after((parent,key)::ledger)out final last->Runs frames refs ledger out final last.
Theorem preserved frames refs ledger out final last:Runs frames refs ledger out final last->Valid ledger frames->Valid last out.
Proof.
 intro Run;induction Run as[frames refs ledger|frames refs ledger owner parent after next key out final last First Tail IH];intro Good;[exact Good|].
 apply IH;eapply one;eassumption.
Qed.
Theorem distinct rows refs out final ledger:Forall(@NoDup nat)rows->Runs(initial rows)refs[]out final ledger->NoDup ledger.
Proof. intros Rows Run;exact(proj1(preserved _ _ _ _ _ _ Run(initialized rows Rows))). Qed.
Definition sources frames:=map T.dependencies frames.
Lemma initial_sources rows:sources(initial rows)=rows.
Proof. unfold sources,initial;rewrite map_map;change(map(fun row=>row)rows=rows);apply map_id. Qed.
Lemma replaced_sources frames:forall parent old next,nth_error frames parent=Some old->
 T.dependencies next=T.dependencies old->sources(A.set T.Frame frames parent next)=sources frames.
Proof.
 induction frames as[|frame rest IH];intros[|parent]old next At Same;try discriminate.
 - cbn[nth_error]in At;injection At as Equal;subst old;cbn[sources map A.set];f_equal;exact Same.
 - cbn[sources map A.set];f_equal;eapply IH;eassumption.
Qed.
Theorem one_sources owner parent frames refs after nextFrames key:
 tick owner parent frames refs=Some(after,nextFrames,Some(parent,key))->sources nextFrames=sources frames.
Proof.
 unfold tick;destruct(nth_error frames parent)as[frame|]eqn:At;[|discriminate].
 destruct(T.tick owner refs frame)as[[[actual next]event]|]eqn:Call;[|discriminate].
 destruct event as[value|];[|discriminate];cbn[option_map];intro Run;injection Run as After Next Key;subst after nextFrames value.
 destruct(T.step_spec owner refs frame actual next key Call)as[Same Rest];eapply replaced_sources;eassumption.
Qed.
Theorem retained_sources frames refs ledger out final last:Runs frames refs ledger out final last->sources out=sources frames.
Proof.
 intro Run;induction Run as[frames refs ledger|frames refs ledger owner parent after next key out final last First Tail IH];[reflexivity|].
 rewrite IH;eapply one_sources;exact First.
Qed.
End SourceSchedulerReleaseLedger.
Print Assumptions SourceSchedulerReleaseLedger.distinct.
