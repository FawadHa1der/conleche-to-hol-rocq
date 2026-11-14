(** Once a first newline has been read, appending bytes preserves the
    complete-line record or the exact malformed-line tag and suffix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanLineLocal ScanCompleteLineLocal ScanLineConsumed.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanLineExtension.
Theorem complete:forall input record rest leftover,
 Scan.naiveLine input=ok(record,Some rest)leftover->forall extra,
 Scan.naiveLine(input++extra)=ok(record,Some(rest++extra))(rest++extra).
Proof.
 intros input record rest leftover accepted extra.
 destruct(ScanLineConsumed.complete_prefix input record rest leftover accepted)as[pre[E[none tail]]];subst input leftover.
 destruct(ScanCompleteLineLocal.line pre none)as[[value same]|[tag[r[suffix same]]]];rewrite same in accepted;[|discriminate].
 inversion accepted;subst value.
 rewrite <-app_assoc;cbn[app];apply same.
Qed.
Theorem failed:forall input tag rest,Scan.naiveLine input=err tag rest->In 10 input->forall extra,
 Scan.naiveLine(input++extra)=err tag(rest++extra).
Proof.
 intros input tag rest failed found extra;destruct(split_first input found)as[pre[tail[E none]]];subst input.
 destruct(ScanCompleteLineLocal.line pre none)as[[value same]|[source_tag[r[suffix same]]]];rewrite same in failed;[discriminate|].
 inversion failed;subst source_tag rest.
 rewrite <-!app_assoc;cbn[app];apply same.
Qed.
End ScanLineExtension.
Print Assumptions ScanLineExtension.complete.
Print Assumptions ScanLineExtension.failed.
