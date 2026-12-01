(** Two disjoint allocated workspace vectors realize the actual target
    marking and stack push, retaining every other target and stack cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState
 AguaLPrepFrontWriteMeaning AguaLHoistNote AguaLHoistIndexWords AguaLHoistSourceIndex.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState
 AguaLPrepFrontWriteMeaning AguaLHoistNote AguaLHoistIndexWords AguaLHoistSourceIndex.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNoteMemory.
Definition noteWrite m target stack cursor chosen value:=
 set64(set64 m(tier0 200)(add target chosen)value)(tier0 200)(add stack cursor)chosen.
Local Opaque U W add sub set64 readWord.
Theorem note_mark_memory m index current target stack cursor found:
 noteGuard m index current target(indexWord found)=true->
 noteMemory m index current target stack cursor(indexWord found)=noteWrite m target stack cursor(W(Z.of_nat found))(add index(W 1)).
Proof. intro Guard;unfold noteMemory;rewrite Guard,encoded_address,encoded_predecessor;reflexivity. Qed.
Theorem note_write_target m target stack total cursor chosen value query:
 PreparationWorkspace m target stack total->U cursor<U total->U chosen<U total->U query<U total->
 readWord(noteWrite m target stack cursor chosen value)(tier0 200)(add target query)=
 if X64Words.eqb query chosen then value else readWord m(tier0 200)(add target query).
Proof.
 intros Geometry Cursor Chosen Query;unfold noteWrite.
 rewrite read_word_set64_index by(intro Same;exact(preparation_addresses m target stack total query cursor Geometry Query Cursor(eq_sym Same))).
 destruct(X64Words.eqb query chosen)eqn:Same.
 - apply X64Words.eqb_spec in Same;subst query;apply read_word_here;exact(proj1(preparation_room m target stack total chosen Geometry Chosen)).
 - apply read_word_set64_index;intro Equal;apply X64Words.eqb_false in Same;apply Same,U_injective.
   apply(f_equal U)in Equal;destruct Geometry as[Separate[Small Room]].
   rewrite !(preparation_address _ _ total)in Equal by(pose proof(U_range total);lia);lia.
Qed.
Theorem note_write_stack_here m target stack total cursor chosen value:
 PreparationWorkspace m target stack total->U cursor<U total->
 readWord(noteWrite m target stack cursor chosen value)(tier0 200)(add stack cursor)=chosen.
Proof.
 intros Geometry Cursor;unfold noteWrite;apply read_word_here;unfold bound;rewrite size_set64;exact(proj2(preparation_room m target stack total cursor Geometry Cursor)).
Qed.
Theorem note_write_stack_old m target stack total cursor chosen value query:
 PreparationWorkspace m target stack total->U cursor<U total->U chosen<U total->U query<U total->query<>cursor->
 readWord(noteWrite m target stack cursor chosen value)(tier0 200)(add stack query)=readWord m(tier0 200)(add stack query).
Proof.
 intros Geometry Cursor Chosen Query Different;unfold noteWrite.
 rewrite read_word_set64_index.
 - apply read_word_set64_index;exact(preparation_addresses m target stack total chosen query Geometry Chosen Query).
 - intro Equal;apply Different,U_injective;apply(f_equal U)in Equal;destruct Geometry as[Separate[Small Room]].
   rewrite !(preparation_address _ _ total)in Equal by assumption;lia.
Qed.
Theorem note_write_geometry m target stack total cursor chosen value:
 PreparationWorkspace m target stack total->PreparationWorkspace(noteWrite m target stack cursor chosen value)target stack total.
Proof. intros[Separate[Small Room]];split;[exact Separate|split;[exact Small|unfold noteWrite;rewrite !size_set64;exact Room]]. Qed.
End AguaLHoistNoteMemory.
Print Assumptions AguaLHoistNoteMemory.note_write_target.
Print Assumptions AguaLHoistNoteMemory.note_write_stack_old.
