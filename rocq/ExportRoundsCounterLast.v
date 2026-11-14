(** A table counter is one past the final index bound in that table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsRecordKeys ExportRoundsKeysPush.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder.
Unset Implicit Arguments.
Module ExportRoundsCounterLast.
Theorem counter records:forall c t,ExportRoundsKeysPush.LastCounter(ExportRoundsRecordKeys.idsT(wt t)records)
 (atTable(stepAll c records)t).
Proof.
 induction records using rev_ind;intros c t;[left;reflexivity|].
 rewrite ExportRoundsRecordKeys.append;cbn[ExportRoundsRecordKeys.idsT];fold(idAt t x).
 rewrite stepAll_append;cbn[stepAll];rewrite step_at.
 destruct(idAt t x);[apply ExportRoundsKeysPush.last_push|rewrite app_nil_r;apply IHrecords].
Qed.
Lemma unique values a b:ExportRoundsKeysPush.LastCounter values a->ExportRoundsKeysPush.LastCounter values b->
 values<>[]->a=b.
Proof. intros[A|A][B|B]Nonempty;try contradiction;lia. Qed.
End ExportRoundsCounterLast.
Print Assumptions ExportRoundsCounterLast.counter.
