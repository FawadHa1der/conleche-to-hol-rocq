(** A reference-pool step changes only its selected unfinished worker.
    Completed task results therefore remain stable while other tasks run. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving CachedPoolOne SourceRefAtomic ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceWorkerFrames.
Import SourceDiagnosticPoolReferences.
Theorem selected mode fe pcs s w out:tick mode fe pcs w s=Some out->
 exists t,nth_error(workers s)w=Some t /\ done t=false /\
 (workers out=workers s \/ exists next,workers out=ExportRoundsSet.set Worker(workers s)w next).
Proof.
 intro Run;unfold tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 exists t;split;[reflexivity|].
 destruct t as[fuel stage history result];cbn[control remaining claims rows]in Run.
 destruct stage as[p| |k|k observed r];[destruct p as[|k|k observed|k observed r|k observed r|]| | |];try discriminate;
 split;try reflexivity;
 repeat match type of Run with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn in Run end;
 try discriminate;inversion Run;subst out;cbn[workers update withNext withLimit];
 first[left;reflexivity|right;eexists;reflexivity].
Qed.
Theorem size mode fe pcs s w out:tick mode fe pcs w s=Some out->length(workers out)=length(workers s).
Proof.
 intro Run;destruct(selected mode fe pcs s w out Run)as[t[At[Active[Same|[next Same]]]]];rewrite Same;
 [reflexivity|apply ExportRoundsSet.size].
Qed.
Lemma set_after B(xs:list B):forall n w next,n<=w->firstn n(ExportRoundsSet.set B xs w next)=firstn n xs.
Proof.
 induction xs as[|x xs IH];intros[|n][|w]next Bound;cbn[firstn ExportRoundsSet.set];try reflexivity;try lia.
 f_equal;apply IH;lia.
Qed.
Theorem prefix mode fe pcs s w out n:
 (forall j t,j<n->nth_error(workers s)j=Some t->done t=true)->
 tick mode fe pcs w s=Some out->firstn n(workers out)=firstn n(workers s).
Proof.
 intros Done Run;destruct(selected mode fe pcs s w out Run)as[t[At[Active[Same|[next Same]]]]];rewrite Same;[reflexivity|].
 apply set_after;destruct(Nat.le_gt_cases n w);[assumption|rewrite(Done w t H At)in Active;discriminate].
Qed.
End SourceDiagnosticPoolReferenceWorkerFrames.
Print Assumptions SourceDiagnosticPoolReferenceWorkerFrames.prefix.
