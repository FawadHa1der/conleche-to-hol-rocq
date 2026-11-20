(** Each separated source operation consumes a finite amount of work. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import CachedPoolInterleaving ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolInterleavingMeasure.
Import CachedPoolInterleaving.
Definition weight t:=match phase t with Done=>0|Idle=>5*remaining t+1
 |Claimed _=>5*remaining t+5|Read _ _=>5*remaining t+4
 |Computed _ _ _=>5*remaining t+3|Published _ _ _=>5*remaining t+2 end.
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
Theorem tick mode fe pcs s w out:CachedPoolInterleaving.tick mode fe pcs w s=Some out->measure out<measure s.
Proof.
 intro Run;unfold CachedPoolInterleaving.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - inversion Run;subst out;unfold measure;cbn[update workers];eapply set_decreases;[exact At|unfold weight;cbn[phase remaining];lia].
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;unfold measure;cbn[workers];eapply set_decreases;
   [exact At|unfold weight;cbn[phase remaining];lia|exact At|unfold weight;cbn[phase remaining];lia].
 - inversion Run;subst out;unfold measure;cbn[update workers];eapply set_decreases;[exact At|unfold weight;cbn[phase remaining];lia].
 - destruct(nth_error pcs k);[|discriminate];destruct(k<?observed);inversion Run;subst out;
   unfold measure;cbn[update workers];eapply set_decreases;
   [exact At|unfold weight;cbn[phase remaining];lia|exact At|unfold weight;cbn[phase remaining];lia].
 - inversion Run;subst out;unfold measure;cbn[workers];eapply set_decreases;[exact At|unfold weight;cbn[phase remaining];lia].
 - inversion Run;subst out;unfold measure;cbn[update workers];eapply set_decreases;[exact At|unfold weight;cbn[phase remaining];lia].
Qed.
End CachedPoolInterleavingMeasure.
Print Assumptions CachedPoolInterleavingMeasure.tick.
