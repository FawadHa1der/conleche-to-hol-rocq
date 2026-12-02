(** The mark-at-push worklist used by the actual closure loop. Each popped
    record supplies its concrete ordered reference list; only membership is
    related to the source declaration, allowing distinct equal handles. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceHoistWalk SourceHoistIndex SourceHoistNoteFold SourceHoistTargetShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistPushWalk.
Inductive Run lookup index(dependencies:nat->list Name):SourceHoistWalk.Target->list nat->SourceHoistWalk.Target->Prop:=
 |done:forall target,Run lookup index dependencies target[]target
 |next:forall target rest current references final,
   (forall name,In name references<->In name(dependencies current))->
   Run lookup index dependencies
    (fst(SourceHoistNoteFold.notes lookup index current references target rest))
    (snd(SourceHoistNoteFold.notes lookup index current references target rest))final->
   Run lookup index dependencies target(rest++[current])final.
Theorem length lookup index dependencies target stack final:
 Run lookup index dependencies target stack final->List.length final=List.length target.
Proof.
 intro Trace;induction Trace;[reflexivity|rewrite IHTrace;apply SourceHoistNoteFold.notes_length].
Qed.
Theorem keeps lookup index dependencies target stack final:
 Run lookup index dependencies target stack final->SourceHoistTargetShape.Keeps target final.
Proof.
 intro Trace;induction Trace;[apply SourceHoistTargetShape.keeps_refl|].
 eapply SourceHoistTargetShape.keeps_trans;[apply SourceHoistTargetShape.notes_keeps|exact IHTrace].
Qed.
Theorem labels lookup index dependencies target stack final:
 Run lookup index dependencies target stack final->SourceHoistTargetShape.Labels index target final.
Proof.
 intro Trace;induction Trace;[apply SourceHoistTargetShape.labels_refl|].
 eapply SourceHoistTargetShape.labels_trans;[apply SourceHoistTargetShape.notes_labels|exact IHTrace].
Qed.
End SourceHoistPushWalk.
Print Assumptions SourceHoistPushWalk.keeps.
Print Assumptions SourceHoistPushWalk.labels.
