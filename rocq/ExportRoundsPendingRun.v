(** Complete actual round-zero pending provenance, joined with the full table invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounterOrder ExportRoundsZero ExportRoundsZeroInvariant
 ExportRoundsZeroShape ExportRoundsZeroGood ExportRoundsZeroGoodRun ExportRoundsPending ExportRoundsPendingStep.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsZero.
Unset Implicit Arguments.
Module ExportRoundsPendingRun.
Lemma steps fuel:forall defaults P c0 recs p c s,length recs-p<=fuel->p<=length recs->
 ExportRoundsZeroInvariant.TablesInv s(firstn p recs)->ExportRoundsPending.Invariant recs p s->
 bad(go defaults P c0 c recs p s)=false->ExportRoundsPending.Invariant recs(length recs)(go defaults P c0 c recs p s).
Proof.
 induction fuel as[|fuel IH];intros defaults P c0 recs p c s Enough Bound Inv Entries Good.
 - assert(p=length recs)by lia;subst p;unfold go;rewrite skipn_all;cbn[runList].
   exact Entries.
 - rewrite source in Good|-*;destruct(p<?length recs)eqn:Inside.
   + apply Nat.ltb_lt in Inside;assert(Found:nth_error recs p=Some(nth p recs LRBlank))by(apply nth_error_nth';exact Inside).
     cbv zeta in Good|-*.
     destruct(bad(step defaults P c0 c p(nth p recs LRBlank)s))eqn:Step.
     * congruence.
     * apply IH;try lia;[|eapply ExportRoundsPendingStep.step_pending;eassumption|exact Good].
       rewrite(take_next LineRec recs p(nth p recs LRBlank)Found);apply ExportRoundsZeroInvariant.step_inv;assumption.
   + apply Nat.ltb_ge in Inside;assert(p=length recs)by lia;subst p;exact Entries.
Qed.
Theorem pending_spec defaults P c0 c recs:bad(round0 defaults P c0 c recs)=false->
 ExportRoundsPending.Invariant recs(length recs)(round0 defaults P c0 c recs).
Proof.
 intro Good;apply(steps(length recs)defaults P c0 recs 0 c initial);try lia.
 - apply ExportRoundsZeroInvariant.initial_inv.
 - apply ExportRoundsPending.initial.
 - exact Good.
Qed.
Theorem round0_spec defaults P c0 c recs:bad(round0 defaults P c0 c recs)=false->
 ExportRoundsZeroShape.TablesInv(round0 defaults P c0 c recs)recs/\
 ExportRoundsZeroGood.EntriesAll P c0 recs(round0 defaults P c0 c recs)recs/\
 ExportRoundsPending.Invariant recs(length recs)(round0 defaults P c0 c recs).
Proof.
 intro Good;split;[apply ExportRoundsZeroShape.round0_inv;exact Good|];split.
 - apply ExportRoundsZeroGoodRun.computed_entries;exact Good.
 - apply pending_spec;exact Good.
Qed.
End ExportRoundsPendingRun.
Print Assumptions ExportRoundsPendingRun.pending_spec.
Print Assumptions ExportRoundsPendingRun.round0_spec.
