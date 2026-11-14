(** Dense and sparse chunk run construction both publish the exact key ranks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsRank ExportRoundsRunInvariant ExportRoundsKeys ExportRoundsKeysFind ExportRoundsKeysRep ExportRoundsPushRun ExportRoundsPushInvariant ExportRoundsKeyRuns ExportRoundsKeyRanks ExportRoundsIdsRuns.
Import ListNotations ExportRoundsKeys ExportRoundsRunInvariant ExportRoundsKeyRuns.
Unset Implicit Arguments.
Module ExportRoundsKeysRuns.
Lemma dense_rank keys base j:ids keys=[]->
 ExportRoundsRuns.rank(ExportRoundsRuns.mkRun(first keys)(first keys+count keys)base)j=
 ExportRoundsKeyRanks.from keys base j 0.
Proof.
 intro Empty;unfold ExportRoundsRuns.rank,ExportRoundsKeyRanks.from,idx;rewrite Empty;
 cbn[ExportRoundsRuns.first ExportRoundsRuns.ending ExportRoundsRuns.rankStart].
 destruct((first keys<=?j)&&(j<?first keys+count keys));reflexivity.
Qed.
Theorem spec keys values base b ending acc:
 ExportRoundsKeysRep.Rep keys values->ExportRoundsKeysFind.Strict values->
 (forall i,i<count keys->b<=keyOf keys i<ending)->b<=ending->RunsOK acc b base->
 RunsOK(keysRuns keys base acc)ending(base+count keys)/\forall j,
 ExportRoundsRank.findRank(keysRuns keys base acc)j=
 ExportRoundsPushRun.orElse _ (ExportRoundsRank.findRank acc j)(ExportRoundsKeyRanks.from keys base j 0).
Proof.
 intros Rep Strict Bounds BeforeEnd OK;unfold keysRuns;destruct(count keys=?0)eqn:EmptyCount.
 - apply Nat.eqb_eq in EmptyCount;rewrite EmptyCount,Nat.add_0_r;split.
   + eapply mono;[exact OK|exact BeforeEnd|lia].
   + intro j;pose proof(ExportRoundsKeyRanks.ended keys base j)as Ended;rewrite EmptyCount in Ended.
     rewrite Ended;destruct(ExportRoundsRank.findRank acc j);reflexivity.
 - apply Nat.eqb_neq in EmptyCount;destruct(ids keys)as[|id rest]eqn:Ids.
   + assert(Key:forall i,keyOf keys i=first keys+i)by(intro i;unfold keyOf;rewrite Ids;reflexivity).
     pose proof(Bounds 0 ltac:(lia))as Low;pose proof(Bounds(count keys-1)ltac:(lia))as High;rewrite Key in Low,High.
     pose proof(ExportRoundsPushInvariant.push acc b base(ExportRoundsRuns.mkRun(first keys)(first keys+count keys)base)
      OK ltac:(cbn;lia)ltac:(cbn;lia)ltac:(cbn;lia))as Result.
     cbn[ExportRoundsRuns.first ExportRoundsRuns.ending ExportRoundsRuns.rankStart]in Result.
     split.
     * eapply mono;[exact Result|lia|lia].
     * intro j;rewrite(ExportRoundsPushRun.find acc _ j(ExportRoundsIdsRuns.ranges acc b base OK))by(cbn;lia).
       rewrite dense_rank by exact Ids;reflexivity.
   + apply ExportRoundsIdsRuns.spec with(values:=values)(b:=b);auto;try lia.
     * intros i Inside;exact(proj2(Bounds i Inside)).
     * rewrite Nat.add_0_r;exact OK.
     * intro Inside;exact(proj1(Bounds 0 Inside)).
Qed.
End ExportRoundsKeysRuns.
Print Assumptions ExportRoundsKeysRuns.spec.
