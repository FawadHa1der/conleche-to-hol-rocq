(** Publication facts for the scheduler's per-worker result arrays. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedPoolOne CachedPoolSchedule ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleRows.
Import CachedPoolSchedule.
Definition all ts:=concat(map rows ts).
Definition Extends old next:=forall entry,In entry(rows old)->In entry(rows next).
Lemma member ts t entry:In t ts->In entry(rows t)->In entry(all ts).
Proof.
 intros Member Value;unfold all;apply in_concat;exists(rows t);split;[apply in_map;exact Member|exact Value].
Qed.
Lemma set_old ts:forall w old next,nth_error ts w=Some old->Extends old next->
 forall entry,In entry(all ts)->In entry(all(ExportRoundsSet.set Worker ts w next)).
Proof.
 induction ts as[|t ts IH];intros[|w]old next At Extend entry Member;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst old.
   change(In entry(rows t++all ts))in Member;change(In entry(rows next++all ts)).
   apply in_app_iff in Member as[Here|Later];apply in_app_iff;[left;apply Extend;exact Here|right;exact Later].
 - cbn[nth_error]in At;change(In entry(rows t++all ts))in Member.
   change(In entry(rows t++all(ExportRoundsSet.set Worker ts w next))).
   apply in_app_iff in Member as[Here|Later];apply in_app_iff;[left;exact Here|right;eapply IH;eauto].
Qed.
Lemma set_new ts w old next entry:nth_error ts w=Some old->In entry(rows next)->
 In entry(all(ExportRoundsSet.set Worker ts w next)).
Proof.
 intros At Value;apply member with(t:=next);[|exact Value].
 apply nth_error_In with(n:=w);rewrite ExportRoundsSet.lookup,Nat.eqb_refl.
 assert(Inside:(w<?length ts)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Inside;reflexivity.
Qed.
Lemma raw mode fe k pc observed old:
 forall entry,In entry old->In entry(fst(CachedPoolOne.raw mode fe k pc observed old)).
Proof.
 unfold CachedPoolOne.raw;destruct(k<?observed);intros entry Member;[apply in_or_app;left;exact Member|exact Member].
Qed.
Theorem tick mode fe pcs s w out:CachedPoolSchedule.tick mode fe pcs w s=Some out->
 forall entry,In entry(all(workers s))->In entry(all(workers out)).
Proof.
 intro Run;unfold CachedPoolSchedule.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;cbn[update workers];eapply set_old;[exact At|intros entry Member;exact Member].
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;cbn[workers];eapply set_old;[exact At|intros entry Member;exact Member|exact At|intros entry Member;exact Member].
 - inversion Run;subst out;cbn[update workers];eapply set_old;[exact At|intros entry Member;exact Member].
 - destruct(nth_error pcs k)as[pc|];[|discriminate];inversion Run;subst out;cbn[workers].
   eapply set_old;[exact At|intros entry Member;apply raw;exact Member].
Qed.
End CachedPoolScheduleRows.
Print Assumptions CachedPoolScheduleRows.tick.
