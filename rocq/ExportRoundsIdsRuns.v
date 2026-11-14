(** Every sparse key is published at its exact rank by the actual measured loop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsRank ExportRoundsRunInvariant ExportRoundsKeys ExportRoundsKeysFind ExportRoundsKeysRep ExportRoundsPushRun ExportRoundsPushInvariant ExportRoundsKeyRuns ExportRoundsKeyRanks.
Import ListNotations ExportRoundsKeys ExportRoundsRunInvariant ExportRoundsKeyRuns.
Unset Implicit Arguments.
Module ExportRoundsIdsRuns.
Lemma or_assoc A(a b c:option A):ExportRoundsPushRun.orElse A(ExportRoundsPushRun.orElse A a b)c=
 ExportRoundsPushRun.orElse A a(ExportRoundsPushRun.orElse A b c).
Proof. destruct a;reflexivity. Qed.
Lemma ranges rs bound size:RunsOK rs bound size->Forall(fun r=>ExportRoundsRuns.first r<=ExportRoundsRuns.ending r)rs.
Proof. intros[Sep All];eapply Forall_impl;[|exact All];intros r Range;unfold ExportRoundsRunInvariant.Range in Range;tauto. Qed.
Lemma finish keys base ending acc b:RunsOK acc b(base+count keys)->b<=ending->
 RunsOK acc ending(base+count keys)/\forall j,ExportRoundsRank.findRank acc j=
 ExportRoundsPushRun.orElse _ (ExportRoundsRank.findRank acc j)(ExportRoundsKeyRanks.from keys base j(count keys)).
Proof.
 intros OK Bound;split;[eapply mono;[exact OK|exact Bound|lia]|].
 intro j;rewrite ExportRoundsKeyRanks.ended;destruct(ExportRoundsRank.findRank acc j);reflexivity.
Qed.
Theorem fuel_spec fuel:forall keys values base ending k acc b,
 ExportRoundsKeysRep.Rep keys values->ExportRoundsKeysFind.Strict values->
 (forall i,i<count keys->keyOf keys i<ending)->k<=count keys->count keys-k<=fuel->
 RunsOK acc b(base+k)->b<=ending->(k<count keys->b<=keyOf keys k)->
 RunsOK(idsFuel fuel keys base k acc)ending(base+count keys)/\
 forall j,ExportRoundsRank.findRank(idsFuel fuel keys base k acc)j=
 ExportRoundsPushRun.orElse _ (ExportRoundsRank.findRank acc j)(ExportRoundsKeyRanks.from keys base j k).
Proof.
 induction fuel as[|fuel IH];intros keys values base ending k acc b Rep Strict Bounds K Enough OK BeforeEnd BeforeKey.
 - assert(k=count keys)by lia;subst k;cbn[idsFuel];apply finish with(b:=b);assumption.
 - cbn[idsFuel];destruct(k<?count keys)eqn:Advance.
   2:{apply Nat.ltb_ge in Advance;assert(k=count keys)by lia;subst k;apply finish with(b:=b);assumption. }
   apply Nat.ltb_lt in Advance.
   assert(Pushed:RunsOK(ExportRoundsPushRun.pushRun acc(one keys base k))(S(keyOf keys k))(base+S k)).
   {pose proof(ExportRoundsPushInvariant.push acc b(base+k)(one keys base k)OK(BeforeKey Advance)ltac:(unfold one;cbn;lia)ltac:(unfold one;cbn;lia))as Push.
    unfold one in Push;cbn[ExportRoundsRuns.first ExportRoundsRuns.ending ExportRoundsRuns.rankStart]in Push.
    replace(base+k+(S(keyOf keys k)-keyOf keys k))with(base+S k)in Push by lia;exact Push. }
   assert(Next: S k<count keys->S(keyOf keys k)<=keyOf keys(S k)).
   {intro Inside;pose proof(ExportRoundsKeyRanks.key_strict keys values k(S k)Rep Strict ltac:(lia)Inside);lia. }
   destruct(IH keys values base ending(S k)(ExportRoundsPushRun.pushRun acc(one keys base k))(S(keyOf keys k))
    Rep Strict Bounds ltac:(lia)ltac:(lia)Pushed ltac:(pose proof(Bounds k Advance);lia)Next)as[Result Lookup].
   split;[exact Result|intro j;rewrite Lookup].
   rewrite(ExportRoundsPushRun.find acc(one keys base k)j(ranges acc b(base+k)OK))by(unfold one;cbn;lia).
   rewrite or_assoc,ExportRoundsKeyRanks.step with(values:=values)by assumption;reflexivity.
Qed.
Theorem spec keys values base ending k acc b:
 ExportRoundsKeysRep.Rep keys values->ExportRoundsKeysFind.Strict values->
 (forall i,i<count keys->keyOf keys i<ending)->k<=count keys->
 RunsOK acc b(base+k)->b<=ending->(k<count keys->b<=keyOf keys k)->
 RunsOK(idsRuns keys base k acc)ending(base+count keys)/\
 forall j,ExportRoundsRank.findRank(idsRuns keys base k acc)j=
 ExportRoundsPushRun.orElse _ (ExportRoundsRank.findRank acc j)(ExportRoundsKeyRanks.from keys base j k).
Proof. intros;apply fuel_spec with(values:=values)(b:=b);auto. Qed.
End ExportRoundsIdsRuns.
Print Assumptions ExportRoundsIdsRuns.spec.
