(** Complete actual round-zero executions compute only source-good entries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounterOrder ExportRoundsZero ExportRoundsZeroInvariant
 ExportRoundsZeroShape ExportRoundsZeroGood ExportRoundsZeroGoodStep.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsZero.
Unset Implicit Arguments.
Module ExportRoundsZeroGoodRun.
Lemma steps fuel:forall defaults P c0 recs p c s,length recs-p<=fuel->p<=length recs->
 ExportRoundsZeroInvariant.TablesInv s(firstn p recs)->ExportRoundsZeroGood.EntriesAll P c0 recs s(firstn p recs)->
 bad(go defaults P c0 c recs p s)=false->ExportRoundsZeroGood.EntriesAll P c0 recs(go defaults P c0 c recs p s)recs.
Proof.
 induction fuel as[|fuel IH];intros defaults P c0 recs p c s Enough Bound Inv Entries Good.
 - assert(p=length recs)by lia;subst p;unfold go;rewrite skipn_all;cbn[runList].
   rewrite firstn_all in Entries;exact Entries.
 - rewrite source in Good|-*;destruct(p<?length recs)eqn:Inside.
   + apply Nat.ltb_lt in Inside;assert(Found:nth_error recs p=Some(nth p recs LRBlank))by(apply nth_error_nth';exact Inside).
     cbv zeta in Good|-*.
     destruct(bad(step defaults P c0 c p(nth p recs LRBlank)s))eqn:Step.
     * congruence.
     * apply IH;try lia;[|eapply ExportRoundsZeroGoodStep.step_good;eassumption|exact Good].
       rewrite(take_next LineRec recs p(nth p recs LRBlank)Found);apply ExportRoundsZeroInvariant.step_inv;assumption.
   + apply Nat.ltb_ge in Inside;assert(p=length recs)by lia;subst p;rewrite firstn_all in Entries;exact Entries.
Qed.
Theorem computed_entries defaults P c0 c recs:bad(round0 defaults P c0 c recs)=false->
 ExportRoundsZeroGood.EntriesAll P c0 recs(round0 defaults P c0 c recs)recs.
Proof.
 intro Good;apply(steps(length recs)defaults P c0 recs 0 c initial);try lia.
 - apply ExportRoundsZeroInvariant.initial_inv.
 - apply ExportRoundsZeroGood.initial.
 - exact Good.
Qed.
Theorem table_spec defaults P c0 c recs:bad(round0 defaults P c0 c recs)=false->
 ExportRoundsZeroShape.TablesInv(round0 defaults P c0 c recs)recs/\
 ExportRoundsZeroGood.EntriesAll P c0 recs(round0 defaults P c0 c recs)recs.
Proof. intro Good;split;[apply ExportRoundsZeroShape.round0_inv|apply computed_entries];exact Good. Qed.
End ExportRoundsZeroGoodRun.
Print Assumptions ExportRoundsZeroGoodRun.computed_entries.
Print Assumptions ExportRoundsZeroGoodRun.table_spec.
