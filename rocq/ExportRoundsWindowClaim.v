(** Exact first-containing-chunk facts for the source window rank claim. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeyRanks ExportRoundsPushRun ExportRoundsWindowRuns.
Import ListNotations ExportRoundsWindowRuns.
Unset Implicit Arguments.
Module ExportRoundsWindowClaim.
Lemma fuel_none steps:forall ks st j c,
 (forall i,i<length ks->c<=i->ExportRoundsKeys.idx(nth i ks ExportRoundsKeys.default)j=None)->
 claimFuel steps ks st j c=None.
Proof.
 induction steps as[|steps IH];intros ks st j c All;[reflexivity|];cbn[claimFuel].
 destruct(c<?length ks)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
 unfold ExportRoundsKeyRanks.from;rewrite All by lia;cbn[ExportRoundsPushRun.orElse].
 apply IH;intros i Bound After;apply All;lia.
Qed.
Theorem none ks st j c:
 (forall i,i<length ks->c<=i->ExportRoundsKeys.idx(nth i ks ExportRoundsKeys.default)j=None)->claim ks st j c=None.
Proof. apply fuel_none. Qed.
Lemma fuel_one steps:forall ks st j c target,length ks-c<=steps->target<length ks->c<=target->
 (forall i,i<length ks->c<=i->i<>target->ExportRoundsKeys.idx(nth i ks ExportRoundsKeys.default)j=None)->
 claimFuel steps ks st j c=ExportRoundsKeyRanks.from(nth target ks ExportRoundsKeys.default)(nth target st 0)j 0.
Proof.
 induction steps as[|steps IH];intros ks st j c target Enough Target Before All;[lia|].
 cbn[claimFuel];assert(Advance:(c<?length ks)=true)by(apply Nat.ltb_lt;lia);rewrite Advance.
 destruct(Nat.eq_dec c target)as[Equal|Different].
 - subst c;rewrite fuel_none by(intros i Bound After;apply All;lia).
   destruct(ExportRoundsKeyRanks.from(nth target ks ExportRoundsKeys.default)(nth target st 0)j 0);reflexivity.
 - unfold ExportRoundsKeyRanks.from at 1;rewrite All by lia;cbn[ExportRoundsPushRun.orElse].
   apply IH;try lia;intros i Bound After Other;apply All;lia.
Qed.
Theorem one ks st j c target:target<length ks->c<=target->
 (forall i,i<length ks->c<=i->i<>target->ExportRoundsKeys.idx(nth i ks ExportRoundsKeys.default)j=None)->
 claim ks st j c=ExportRoundsKeyRanks.from(nth target ks ExportRoundsKeys.default)(nth target st 0)j 0.
Proof. intros;apply fuel_one;auto. Qed.
End ExportRoundsWindowClaim.
