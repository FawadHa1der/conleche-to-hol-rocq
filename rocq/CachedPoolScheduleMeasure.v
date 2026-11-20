(** Every finite scheduler transition consumes work. The measure counts
    remaining claim fuel and the unfinished claim/read/completion stages. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import CachedPoolSchedule ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleMeasure.
Import CachedPoolSchedule.
Definition weight t:=match phase t with Done=>0|Idle=>3*remaining t+1|Claimed _=>3*remaining t+3|Read _ _=>3*remaining t+2 end.
Definition total ts:=fold_right(fun t n=>weight t+n)0 ts.
Definition measure s:=total(workers s).
Lemma set_decreases ts:forall w old next,nth_error ts w=Some old->weight next<weight old->
 total(ExportRoundsSet.set Worker ts w next)<total ts.
Proof.
 induction ts as[|t ts IH];intros[|w]old next At Decrease;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst old;change(weight next+total ts<weight t+total ts);lia.
 - cbn[nth_error]in At;change(weight t+total(ExportRoundsSet.set Worker ts w next)<weight t+total ts).
   pose proof(IH w old next At Decrease);lia.
Qed.
Theorem tick mode fe pcs s w out:CachedPoolSchedule.tick mode fe pcs w s=Some out->measure out<measure s.
Proof.
 intro Run;unfold CachedPoolSchedule.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;unfold measure;cbn[update workers];eapply set_decreases;[exact At|unfold weight;cbn[phase remaining];lia].
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;unfold measure;cbn[workers];eapply set_decreases;
   [exact At|unfold weight;cbn[phase remaining];lia|exact At|unfold weight;cbn[phase remaining];lia].
 - inversion Run;subst out;unfold measure;cbn[update workers];eapply set_decreases;[exact At|unfold weight;cbn[phase remaining];lia].
 - destruct(nth_error pcs k);[|discriminate];inversion Run;subst out;unfold measure;cbn[workers];eapply set_decreases;
   [exact At|unfold weight;cbn[phase remaining];lia].
Qed.
Lemma initial_measure count n:measure(initial count n)=count*(3*(S n)+1).
Proof.
 unfold measure,initial;cbn[workers];induction count;[reflexivity|].
 change(weight(mkWorker(S n)Idle[][])+total(repeat(mkWorker(S n)Idle[][])count)=S count*(3*S n+1)).
 rewrite IHcount;unfold weight;cbn[phase remaining];lia.
Qed.
End CachedPoolScheduleMeasure.
Print Assumptions CachedPoolScheduleMeasure.tick.
