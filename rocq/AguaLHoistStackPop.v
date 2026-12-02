(** The literal work-stack pop reads the last source position and leaves
    the exact shorter initialized note state, with modular arithmetic justified. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLStackFrames AguaLArenaPoolReadback
 AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLHoistStackArray AguaLHoistNoteState AguaLHoistCloseGo
 SourceHoistKnowledge SourceHoistStackBounds.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLStackFrames AguaLArenaPoolReadback
 AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLHoistStackArray AguaLHoistNoteState AguaLHoistCloseGo.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistStackPop.
Local Opaque U W add sub readWord.
Theorem count_word count n:U count=Z.of_nat(Datatypes.S n)->count=add(W(Z.of_nat n))(W 1).
Proof. intro Count;rewrite add_word_nat_next,<-Count;symmetry;apply W_U. Qed.
Theorem count_pop count n:U count=Z.of_nat(Datatypes.S n)->sub count(W 1)=W(Z.of_nat n).
Proof. intro Count;rewrite(count_word count n Count),add_sub_restore;reflexivity. Qed.
Theorem address stack count n:U count=Z.of_nat(Datatypes.S n)->sub(add stack count)(W 1)=add stack(W(Z.of_nat n)).
Proof. intro Count;rewrite(count_word count n Count),<-add_assoc,add_sub_restore;reflexivity. Qed.
Theorem empty m target stack total targets entries:
 NoteState m target stack total(W 0)targets entries->entries=[].
Proof.
 intros[Geometry Total Targets Stack Count Marks Distinct];change(U(W 0))with 0 in Count.
 destruct entries as[|head tail];[reflexivity|cbn[List.length]in Count;lia].
Qed.
Lemma last_entry(entries:list nat):entries<>[]->exists rest current,entries=rest++[current].
Proof.
 induction entries as[|head tail IH];intro Nonempty;[contradiction|].
 destruct tail as[|next tail];[exists[],head;reflexivity|].
 destruct(IH ltac:(discriminate))as[rest[current Equal]];exists(head::rest),current;cbn[app];f_equal;exact Equal.
Qed.
Theorem nonzero m target stack total count targets entries:
 count<>W 0->NoteState m target stack total count targets entries->exists rest current,entries=rest++[current].
Proof.
 intros Nonzero[Geometry Total Targets Stack Count Marks Distinct];apply last_entry;intro Empty;subst entries.
 apply Nonzero,U_injective;change(U(W 0))with 0;exact Count.
Qed.
Theorem pop m target stack total count targets rest current:
 NoteState m target stack total count targets(rest++[current])->
 stackKey m stack count=W(Z.of_nat current)/\U(W(Z.of_nat current))=Z.of_nat current/\
 (current<List.length targets)%nat/\NoteState m target stack total(sub count(W 1))targets rest.
Proof.
 intros[Geometry Total Targets Stack Count Marks Distinct].
 replace(List.length(rest++[current]))with(Datatypes.S(List.length rest))in Count by(rewrite app_length;cbn[List.length];lia).
 assert(Member:In current(rest++[current]))by(apply in_or_app;right;left;reflexivity).
 assert(Bound:(current<List.length targets)%nat)by(exact(SourceHoistKnowledge.bound targets current(Marks current Member))).
 split.
 - unfold stackKey;rewrite(address stack count(List.length rest)Count).
   apply(Stack(List.length rest)current);rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity.
 - split.
   + apply(preparation_index_unsigned total current);rewrite Total;lia.
   + split;[exact Bound|constructor;try assumption].
     * intros position value Found;apply Stack;rewrite nth_error_app1;[exact Found|apply nth_error_Some;rewrite Found;discriminate].
     * rewrite(count_pop count(List.length rest)Count),U_W;apply Z.mod_small;pose proof(U_range count)as Range;rewrite Count in Range;lia.
     * intros position Found;apply Marks;apply in_or_app;left;exact Found.
     * exact(NoDup_app_remove_r rest[current]Distinct).
Qed.
End AguaLHoistStackPop.
Print Assumptions AguaLHoistStackPop.pop.
