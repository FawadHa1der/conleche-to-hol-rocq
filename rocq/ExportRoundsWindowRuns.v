(** The source window run loop and its first-containing-chunk rank claim. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsPushRun ExportRoundsKeyRuns ExportRoundsKeyRanks.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsWindowRuns.
Fixpoint fuel steps ks st c acc:=match steps with
 |0=>acc|S steps=>if c<?length ks then
   fuel steps ks st(S c)(ExportRoundsKeyRuns.keysRuns(nth c ks ExportRoundsKeys.default)(nth c st 0)acc)else acc end.
Definition go ks st c acc:=fuel(length ks-c)ks st c acc.
Fixpoint claimFuel steps ks st j c:=match steps with
 |0=>None|S steps=>if c<?length ks then
   ExportRoundsPushRun.orElse _ (ExportRoundsKeyRanks.from(nth c ks ExportRoundsKeys.default)(nth c st 0)j 0)
    (claimFuel steps ks st j(S c))else None end.
Definition claim ks st j c:=claimFuel(length ks-c)ks st j c.
Lemma irrelevant steps1:forall steps2 ks st c acc,length ks-c<=steps1->length ks-c<=steps2->
 fuel steps1 ks st c acc=fuel steps2 ks st c acc.
Proof.
 induction steps1 as[|steps1 IH];intros steps2 ks st c acc Enough1 Enough2.
 - destruct steps2;[reflexivity|];cbn[fuel];assert(Stop:(c<?length ks)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct steps2.
   + cbn[fuel];assert(Stop:(c<?length ks)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[fuel];destruct(c<?length ks)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;apply IH;lia.
Qed.
Lemma claim_irrelevant steps1:forall steps2 ks st j c,length ks-c<=steps1->length ks-c<=steps2->
 claimFuel steps1 ks st j c=claimFuel steps2 ks st j c.
Proof.
 induction steps1 as[|steps1 IH];intros steps2 ks st j c Enough1 Enough2.
 - destruct steps2;[reflexivity|];cbn[claimFuel];assert(Stop:(c<?length ks)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct steps2.
   + cbn[claimFuel];assert(Stop:(c<?length ks)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[claimFuel];destruct(c<?length ks)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;f_equal;apply IH;lia.
Qed.
Theorem source ks st c acc:go ks st c acc=
 if c<?length ks then go ks st(S c)(ExportRoundsKeyRuns.keysRuns(nth c ks ExportRoundsKeys.default)(nth c st 0)acc)else acc.
Proof.
 unfold go at 1;rewrite(irrelevant(length ks-c)(S(length ks-c))ks st c acc)by lia;cbn[fuel].
 destruct(c<?length ks)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;apply irrelevant;lia.
Qed.
Theorem claim_source ks st j c:claim ks st j c=
 if c<?length ks then ExportRoundsPushRun.orElse _
 (ExportRoundsKeyRanks.from(nth c ks ExportRoundsKeys.default)(nth c st 0)j 0)(claim ks st j(S c))else None.
Proof.
 unfold claim at 1;rewrite(claim_irrelevant(length ks-c)(S(length ks-c))ks st j c)by lia;cbn[claimFuel].
 destruct(c<?length ks)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;f_equal;apply claim_irrelevant;lia.
Qed.
End ExportRoundsWindowRuns.
Print Assumptions ExportRoundsWindowRuns.source.
Print Assumptions ExportRoundsWindowRuns.claim_source.
