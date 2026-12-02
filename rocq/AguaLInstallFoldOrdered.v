(** A successful literal installation fold with bounded initial indices calls
    each declaration index exactly once in ascending order. Word wrap cannot
    occur before the exact terminal index. Actual declaration calls remain
    in the trace; their checker meaning is a separate obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontSourceLinePhysical AguaLInstallFoldTrace.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontSourceLinePhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallFoldOrdered.
Inductive Ordered p stepName:nat->nat->word->mem->word->mem->Prop:=
 |done index accumulator m:Ordered p stepName index index accumulator m accumulator m
 |next index limit accumulator m fuel start returned middle result final:
   (index<limit)%nat->heap start=m->
   invoke p(exec p fuel)stepName[W(Z.of_nat index);accumulator]start=Ok(returned,middle)->
   Ordered p stepName(Datatypes.S index)limit(hd(W 0)returned)(heap middle)result final->
   Ordered p stepName index limit accumulator m result final.
Local Opaque word U W add.
Theorem bounded p stepName current stop accumulator initial result final:
 AguaLInstallFoldTrace.Run p stepName current stop accumulator initial result final->
 forall index limit,current=W(Z.of_nat index)->stop=W(Z.of_nat limit)->
 (index<=limit)%nat->Z.of_nat limit<wordModulus->
 Ordered p stepName index limit accumulator initial result final.
Proof.
 intro Trace;induction Trace as[current accumulator m|current stop accumulator m fuel start returned middle result final Different Heap Call Tail IH];
 intros index limit Current Stop Bound Fits.
 - assert(Equal:index=limit).
   { rewrite Current in Stop;apply(f_equal U)in Stop;rewrite !word_constant_value in Stop by lia;lia. }
   subst limit;constructor.
 - assert(Before:(index<limit)%nat).
   { destruct(Nat.lt_ge_cases index limit);[assumption|exfalso;apply Different;rewrite Current,Stop;f_equal;lia]. }
   eapply next with(fuel:=fuel)(start:=start)(returned:=returned)(middle:=middle).
   + exact Before.
   + exact Heap.
   + rewrite <-Current;exact Call.
   + apply IH;[rewrite Current,line_natural_next;f_equal;f_equal;lia|exact Stop|lia|exact Fits].
Qed.
Theorem complete p stepName limit accumulator initial result final:
 Z.of_nat limit<wordModulus->
 AguaLInstallFoldTrace.Run p stepName(W 0)(W(Z.of_nat limit))accumulator initial result final->
 Ordered p stepName 0 limit accumulator initial result final.
Proof. intros Fits Trace;exact(bounded p stepName _ _ _ _ _ _ Trace 0 limit eq_refl eq_refl ltac:(lia)Fits). Qed.
End AguaLInstallFoldOrdered.
Print Assumptions AguaLInstallFoldOrdered.complete.
