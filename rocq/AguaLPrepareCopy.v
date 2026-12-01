(** A suffix-copy store writes only its selected output index. The
    allocated used vector and every source decision remain unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState
 AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLPrepareCandidateMeaning AguaLPrepareIndexedRows.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState
 AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLPrepareCandidateMeaning AguaLPrepareIndexedRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareCopy.
Definition copy m out next index:=set64 m(tier0 200)(add out next)index.
Theorem geometry m out used total next index:PreparationWorkspace m out used total->
 PreparationWorkspace(copy m out next index)out used total.
Proof. intros[Separate[Small Room]];split;[exact Separate|split;[exact Small|unfold copy;rewrite size_set64;exact Room]]. Qed.
Theorem used_frame m out used total next index query:PreparationWorkspace m out used total->U next<U total->U query<U total->
 readWord(copy m out next index)(tier0 200)(add used query)=readWord m(tier0 200)(add used query).
Proof. intros Geometry Next Query;unfold copy;apply read_word_set64_index;apply(preparation_addresses m out used total next query Geometry Next Query). Qed.
Theorem remaining m out used total next index first ds:PreparationWorkspace m out used total->U next<U total->
 Z.of_nat(first+List.length ds)<=U total->
 preparationRemaining(copy m out next index)used first ds=preparationRemaining m used first ds.
Proof.
 intros Geometry Next End;unfold preparationRemaining;f_equal;apply unused_rows_ext;intros item Member.
 pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first ds)item Member)as[Low High].
 unfold preparationUsed;rewrite(used_frame m out used total next index(W(Z.of_nat(fst item)))Geometry Next).
 - reflexivity.
 - rewrite(preparation_index_unsigned total(fst item))by lia;lia.
Qed.
Theorem output m out used total next index:PreparationWorkspace m out used total->U next<U total->
 readWord(copy m out next index)(tier0 200)(add out next)=index.
Proof. intros Geometry Next;unfold copy;apply read_word_here;exact(proj1(preparation_room m out used total next Geometry Next)). Qed.
End AguaLPrepareCopy.
Print Assumptions AguaLPrepareCopy.remaining.
