(** Every completed window run has exactly the source chunk-key rank claim. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysFind ExportRoundsKeysRep ExportRoundsRunInvariant ExportRoundsRank ExportRoundsPushRun ExportRoundsIdsRuns ExportRoundsKeysRuns ExportRoundsWindowRuns.
Import ListNotations ExportRoundsWindowRuns.
Unset Implicit Arguments.
Module ExportRoundsWindowRanks.
Definition Geometry ks(bound:nat->nat):=forall c,c<length ks->exists values,
 ExportRoundsKeysRep.Rep(nth c ks ExportRoundsKeys.default)values/\ExportRoundsKeysFind.Strict values/\
 forall i,i<ExportRoundsKeys.count(nth c ks ExportRoundsKeys.default)->
 bound c<=ExportRoundsKeys.keyOf(nth c ks ExportRoundsKeys.default)i<bound(S c).
Definition RankSteps ks st:=forall c,c<length ks->nth(S c)st 0=nth c st 0+ExportRoundsKeys.count(nth c ks ExportRoundsKeys.default).
Theorem fuel_spec steps:forall ks st bound c acc,Geometry ks bound->
 (forall i,i<length ks->bound i<=bound(S i))->RankSteps ks st->c<=length ks->length ks-c<=steps->
 ExportRoundsRunInvariant.RunsOK acc(bound c)(nth c st 0)->
 ExportRoundsRunInvariant.RunsOK(fuel steps ks st c acc)(bound(length ks))(nth(length ks)st 0)/\forall j,
 ExportRoundsRank.findRank(fuel steps ks st c acc)j=
 ExportRoundsPushRun.orElse _ (ExportRoundsRank.findRank acc j)(claimFuel steps ks st j c).
Proof.
 induction steps as[|steps IH];intros ks st bound c acc Keys Mono Rank C Enough OK.
 - assert(c=length ks)by lia;subst c;split;[exact OK|intro j;cbn[fuel claimFuel];destruct(ExportRoundsRank.findRank acc j);reflexivity].
 - cbn[fuel claimFuel];destruct(c<?length ks)eqn:Advance.
   2:{apply Nat.ltb_ge in Advance;assert(c=length ks)by lia;subst c;split;[exact OK|intro j;destruct(ExportRoundsRank.findRank acc j);reflexivity]. }
   apply Nat.ltb_lt in Advance;destruct(Keys c Advance)as[values[Rep[Strict Bounds]]].
   destruct(ExportRoundsKeysRuns.spec(nth c ks ExportRoundsKeys.default)values(nth c st 0)(bound c)(bound(S c))acc
    Rep Strict Bounds(Mono c Advance)OK)as[Next Lookup].
   rewrite<-(Rank c Advance)in Next.
   destruct(IH ks st bound(S c)_ Keys Mono Rank ltac:(lia)ltac:(lia)Next)as[Result Rest].
   split;[exact Result|intro j;rewrite Rest,Lookup,ExportRoundsIdsRuns.or_assoc;reflexivity].
Qed.
Theorem spec ks st bound c acc:Geometry ks bound->
 (forall i,i<length ks->bound i<=bound(S i))->RankSteps ks st->c<=length ks->
 ExportRoundsRunInvariant.RunsOK acc(bound c)(nth c st 0)->
 ExportRoundsRunInvariant.RunsOK(go ks st c acc)(bound(length ks))(nth(length ks)st 0)/\forall j,
 ExportRoundsRank.findRank(go ks st c acc)j=
 ExportRoundsPushRun.orElse _ (ExportRoundsRank.findRank acc j)(claim ks st j c).
Proof. intros;apply fuel_spec;auto. Qed.
End ExportRoundsWindowRanks.
Print Assumptions ExportRoundsWindowRanks.spec.
