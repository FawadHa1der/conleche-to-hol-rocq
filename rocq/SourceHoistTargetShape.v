(** A hoist pass preserves every old target value and introduces only the
    current scan index. Thus equality of marked sets determines all slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistMarkLookup SourceHoistTargetBounds
 SourceHoistKnowledge SourceHoistNoteFold SourceHoistIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistTargetShape.
Definition Keeps(before after:SourceHoistWalk.Target):=forall position value,
 nth_error before position=Some(Some value)->nth_error after position=Some(Some value).
Definition Labels index(before after:SourceHoistWalk.Target):=forall position value,
 nth_error after position=Some(Some value)->nth_error before position=Some(Some value)\/value=index.
Lemma keeps_refl target:Keeps target target.
Proof. intros position value Read;exact Read. Qed.
Lemma keeps_trans first middle last:Keeps first middle->Keeps middle last->Keeps first last.
Proof. intros First Last position value Read;apply Last,First;exact Read. Qed.
Lemma labels_refl index target:Labels index target target.
Proof. intros position value Read;left;exact Read. Qed.
Lemma labels_trans index first middle last:Labels index first middle->Labels index middle last->Labels index first last.
Proof.
 intros First Last position value Read;destruct(Last position value Read)as[Earlier|New];[exact(First position value Earlier)|right;exact New].
Qed.
Lemma mark_labels index target chosen:Labels index target(SourceHoistWalk.mark chosen index target).
Proof.
 intros position value Read;destruct(Nat.eq_dec position chosen)as[Same|Different].
 - subst position;right;assert(Bound:chosen<List.length target).
   { rewrite <-SourceHoistWalk.mark_length with(k:=chosen)(i:=index);apply nth_error_Some;rewrite Read;discriminate. }
   rewrite(SourceHoistMarkLookup.mark_at target chosen index Bound)in Read;inversion Read;reflexivity.
 - left;rewrite SourceHoistMarkLookup.mark_other in Read by exact Different;exact Read.
Qed.
Theorem run_labels index edges target stack final:
 SourceHoistWalk.Run index edges target stack final->Labels index target final.
Proof.
 intro Run;induction Run;[apply labels_refl|exact IHRun|eapply labels_trans;[apply mark_labels|exact IHRun]].
Qed.
Theorem run_keeps index edges target stack final:
 SourceHoistWalk.Run index edges target stack final->SourceHoistTargetBounds.TargetBelow(S index)target->Keeps target final.
Proof.
 intro Run;induction Run;intro Below;[apply keeps_refl|apply IHRun;exact Below|].
 intros position value Read;apply IHRun.
 - apply SourceHoistTargetBounds.mark;[exact Below|lia].
 - assert(Different:position<>k).
   { intro Same;subst position.
     assert(Known:SourceHoistKnowledge.Known target k)by(exists value;exact Read).
     pose proof(proj2(SourceHoistKnowledge.pending_false index target k Below)Known)as False;congruence. }
   rewrite SourceHoistMarkLookup.mark_other by exact Different;exact Read.
Qed.
Theorem step_keeps index current found target stack:
 Keeps target(fst(SourceHoistNoteFold.step index current found target stack)).
Proof.
 intros position value Read;destruct found as[chosen|];[|exact Read].
 destruct(Nat.eq_dec position chosen)as[Same|Different].
 - subst chosen;rewrite(SourceHoistNoteFold.marked_skip index current target stack position value Read);exact Read.
 - unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen));cbn[fst];[rewrite SourceHoistMarkLookup.mark_other by exact Different|];exact Read.
Qed.
Theorem step_labels index current found target stack:
 Labels index target(fst(SourceHoistNoteFold.step index current found target stack)).
Proof.
 destruct found as[chosen|];[|apply labels_refl].
 unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen));cbn[fst];[apply mark_labels|apply labels_refl].
Qed.
Theorem notes_keeps lookup index current names:forall target stack,
 Keeps target(fst(SourceHoistNoteFold.notes lookup index current names target stack)).
Proof.
 induction names;intros target stack;cbn[SourceHoistNoteFold.notes fst];[apply keeps_refl|].
 eapply keeps_trans;[apply step_keeps|apply IHnames].
Qed.
Theorem notes_labels lookup index current names:forall target stack,
 Labels index target(fst(SourceHoistNoteFold.notes lookup index current names target stack)).
Proof.
 induction names;intros target stack;cbn[SourceHoistNoteFold.notes fst];[apply labels_refl|].
 eapply labels_trans;[apply step_labels|apply IHnames].
Qed.
Lemma slot_ext(left right:SourceHoistWalk.Target):
 (forall position,nth_error left position=nth_error right position)->left=right.
Proof.
 revert right;induction left as[|head tail IH];intros[|other rest]Slots;[reflexivity| | |].
 - specialize(Slots 0);discriminate.
 - specialize(Slots 0);discriminate.
 - assert(Heads:head=other)by(pose proof(Slots 0)as First;cbn[nth_error]in First;congruence).
   subst other;f_equal;apply IH;intro position;exact(Slots(S position)).
Qed.
Theorem exact index before left right:
 List.length left=List.length before->List.length right=List.length before->
 Keeps before left->Keeps before right->Labels index before left->Labels index before right->
 (forall position,SourceHoistKnowledge.Known left position<->SourceHoistKnowledge.Known right position)->left=right.
Proof.
 intros LeftLength RightLength LeftKeeps RightKeeps LeftLabels RightLabels Same;apply slot_ext;intro position.
 destruct(nth_error before position)as[slot|]eqn:Before.
 - destruct slot as[old|].
   + rewrite(LeftKeeps position old Before),(RightKeeps position old Before);reflexivity.
   + assert(Bound:position<List.length before)by(apply nth_error_Some;rewrite Before;discriminate).
     destruct(nth_error left position)as[leftSlot|]eqn:Left.
     2:{ apply nth_error_None in Left;lia. }
     destruct(nth_error right position)as[rightSlot|]eqn:Right.
     2:{ apply nth_error_None in Right;lia. }
     destruct leftSlot as[l|],rightSlot as[r|];[| | |reflexivity].
     * destruct(LeftLabels position l Left)as[Old|L];[rewrite Before in Old;discriminate|].
       destruct(RightLabels position r Right)as[Old|R];[rewrite Before in Old;discriminate|].
       subst l r;reflexivity.
     * assert(Known:SourceHoistKnowledge.Known right position)by(apply Same;exists l;exact Left).
       destruct Known as[value Read];rewrite Right in Read;discriminate.
     * assert(Known:SourceHoistKnowledge.Known left position)by(apply Same;exists r;exact Right).
       destruct Known as[value Read];rewrite Left in Read;discriminate.
 - apply nth_error_None in Before.
   assert(Left:nth_error left position=None)by(apply nth_error_None;lia).
   assert(Right:nth_error right position=None)by(apply nth_error_None;lia).
   rewrite Left,Right;reflexivity.
Qed.
End SourceHoistTargetShape.
Print Assumptions SourceHoistTargetShape.run_keeps.
Print Assumptions SourceHoistTargetShape.notes_labels.
Print Assumptions SourceHoistTargetShape.exact.
