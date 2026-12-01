(** Ordered declaration meanings at the actual preparation output indices. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLPrepareSourcePick AguaLPrepareIndexedRows
 AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepareSourcePick AguaLPrepareIndexedRows
 AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareOutput.
Fixpoint PreparationOutput m out index declarations(output:list Declaration):Prop:=match output with
 |[]=>True
 |declaration::rest=>nth_error declarations(Z.to_nat(U(readWord m(tier0 200)(add out index))))=Some declaration/\
   PreparationOutput m out(add index(W 1))declarations rest
 end.
Theorem preparation_remaining_initial m used total first ds:
 Z.of_nat(first+List.length ds)<=U total->
 (forall index,U index<U total->readWord m(tier0 200)(add used index)=W 0)->
 preparationRemaining m used first ds=ds.
Proof.
 intros End Zero;unfold preparationRemaining.
 assert(Unused:unusedRows(preparationUsed m used)(indexedRows first ds)=indexedRows first ds).
 { assert(All:Forall(fun item=>negb(preparationUsed m used(fst item))=true)(indexedRows first ds)).
   { apply Forall_forall;intros item Member.
   pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first ds)item Member)as[Low High].
   unfold preparationUsed;rewrite Zero by(rewrite(preparation_index_unsigned total(fst item))by lia;lia).
   rewrite X64Words.eqb_refl;reflexivity. }
   unfold unusedRows;induction All as[|item rest Head Tail IH];[reflexivity|cbn[filter];rewrite Head,IH;reflexivity]. }
 rewrite Unused;apply indexed_rows_names.
Qed.
End AguaLPrepareOutput.
Print Assumptions AguaLPrepareOutput.preparation_remaining_initial.
