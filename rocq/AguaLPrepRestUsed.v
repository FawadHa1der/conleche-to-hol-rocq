(** The actual suffix traversal preserves every allocated used mark, so
    later output writes cannot change the source remaining-stream choice. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepRestFrame
 AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLPrepareCandidateMeaning AguaLPrepareIndexedRows.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepRestFrame
 AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLPrepareCandidateMeaning AguaLPrepareIndexedRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepRestUsed.
Theorem used_frame n m out used total next index query:
 PreparationWorkspace m out used total->U index+Z.of_nat n<=U total->U next<=U index->U query<U total->
 readWord(snd(prepRestResult n m out used next index))(tier0 200)(add used query)=readWord m(tier0 200)(add used query).
Proof.
 intros Geometry End Order Query;destruct Geometry as[Separate[Small Room]].
 apply prep_rest_outside;[pose proof(U_range total);lia|exact Order|right].
 rewrite(preparation_address used query total Small Query);pose proof(U_range query);lia.
Qed.
Theorem remaining n m out used total next index first ds:
 PreparationWorkspace m out used total->U index+Z.of_nat n<=U total->U next<=U index->
 Z.of_nat(first+List.length ds)<=U total->
 preparationRemaining(snd(prepRestResult n m out used next index))used first ds=preparationRemaining m used first ds.
Proof.
 intros Geometry End Order Bound;unfold preparationRemaining;f_equal;apply unused_rows_ext;intros item Member.
 pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first ds)item Member)as[Low High].
 unfold preparationUsed;rewrite(used_frame n m out used total next index(W(Z.of_nat(fst item)))Geometry End Order).
 - reflexivity.
 - rewrite(preparation_index_unsigned total(fst item))by lia;lia.
Qed.
End AguaLPrepRestUsed.
Print Assumptions AguaLPrepRestUsed.remaining.
