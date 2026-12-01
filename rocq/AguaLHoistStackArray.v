(** Increasing physical stack cells represent the source stack in push
    order; the final cell is therefore the next LIFO pop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLHoistNoteMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLHoistNoteMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistStackArray.
Definition StackArray m base(stack:list nat):=forall position value,nth_error stack position=Some value->
 readWord m(tier0 200)(add base(W(Z.of_nat position)))=W(Z.of_nat value).
Local Opaque U W add sub set64 readWord.
Theorem push m target stack total cursor chosen value entries:
 PreparationWorkspace m target stack total->U cursor=Z.of_nat(List.length entries)->U cursor<U total->
 Z.of_nat chosen<U total->StackArray m stack entries->
 StackArray(noteWrite m target stack cursor(W(Z.of_nat chosen))value)stack(entries++[chosen]).
Proof.
 intros Geometry Cursor Inside Chosen Before query result Found.
 assert(ChosenValue:U(W(Z.of_nat chosen))=Z.of_nat chosen)by(apply(preparation_index_unsigned total chosen);exact Chosen).
 destruct(Nat.lt_ge_cases query(List.length entries))as[Old|New].
 - rewrite nth_error_app1 in Found by exact Old.
   assert(Query:U(W(Z.of_nat query))=Z.of_nat query)by(apply(preparation_index_unsigned total query);lia).
   rewrite(note_write_stack_old m target stack total cursor(W(Z.of_nat chosen))value(W(Z.of_nat query))Geometry Inside
     ltac:(rewrite ChosenValue;exact Chosen)ltac:(rewrite Query;lia)).
   + exact(Before query result Found).
   + intro Equal;apply(f_equal U)in Equal;rewrite Query,Cursor in Equal;lia.
 - rewrite nth_error_app2 in Found by exact New.
   destruct(query-List.length entries)%nat eqn:Offset;[|destruct n;discriminate].
   cbn[nth_error]in Found;injection Found as Same;subst result.
   assert(Position:query=List.length entries)by lia;subst query.
   assert(Word:W(Z.of_nat(List.length entries))=cursor)by(rewrite <-Cursor;apply W_U).
   rewrite Word;apply(note_write_stack_here m target stack total cursor(W(Z.of_nat chosen))value Geometry Inside).
Qed.
End AguaLHoistStackArray.
Print Assumptions AguaLHoistStackArray.push.
