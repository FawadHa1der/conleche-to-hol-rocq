(** A bounded target mark and stack push preserve the order vector below
    the target slice and every workspace cell beyond the stack slice. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLHoistNoteMemory AguaLHoistSeenOnly.
Import X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLHoistNoteMemory AguaLHoistSeenOnly.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNoteOutside.
Definition Outside target stack total before after:=forall query,
 U query<U target\/U stack+U total<=U query->readWord after(tier0 200)query=readWord before(tier0 200)query.
Theorem refl target stack total m:Outside target stack total m m.
Proof. intros query Away;reflexivity. Qed.
Theorem trans target stack total first middle last:
 Outside target stack total first middle->Outside target stack total middle last->Outside target stack total first last.
Proof. intros First Last query Away;rewrite(Last query Away);exact(First query Away). Qed.
Theorem seen target stack total first last:
 SeenOnly first last->Outside target stack total first last.
Proof. intros Frame query Away;apply(AguaLHoistSeenOnly.workspace first last query Frame). Qed.
Theorem order_cell target stack total first last order position:
 Outside target stack total first last->U order+U total<=U target->U position<U total->
 readWord last(tier0 200)(add order position)=readWord first(tier0 200)(add order position).
Proof.
 intros Frame Order Position;apply Frame;left;pose proof(U_range target).
 rewrite(preparation_address order position total)by lia;lia.
Qed.
Theorem address_other m target stack total base offset query:
 PreparationWorkspace m target stack total->(base=target\/base=stack)->U offset<U total->
 (U query<U target\/U stack+U total<=U query)->add base offset<>query.
Proof.
 intros[Separate[Small Room]]Base Offset Away Same;apply(f_equal U)in Same.
 pose proof(U_range total);pose proof(U_range offset);pose proof(U_range target);pose proof(U_range stack).
 destruct Base as[->| ->];rewrite(preparation_address _ _ total)in Same by lia;destruct Away;lia.
Qed.
Theorem write m target stack total cursor chosen value:
 PreparationWorkspace m target stack total->U cursor<U total->U chosen<U total->
 Outside target stack total m(noteWrite m target stack cursor chosen value).
Proof.
 intros Geometry Cursor Chosen query Away;unfold noteWrite.
 rewrite read_word_set64_index.
 - apply read_word_set64_index;eapply address_other;[exact Geometry|left;reflexivity|exact Chosen|exact Away].
 - eapply address_other;[exact Geometry|right;reflexivity|exact Cursor|exact Away].
Qed.
End AguaLHoistNoteOutside.
Print Assumptions AguaLHoistNoteOutside.write.
