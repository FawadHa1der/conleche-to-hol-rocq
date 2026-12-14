(** Sufficient fuel for the EREC walks in Arena/Promote.lean.
    A walk supplies the individual successful element calls. All list
    control, bounds checks and recursive calls are derived. The source
    offsets may overlap the destination. Each read sees the current heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFuel AguaLArenaSlots
 AguaLArenaMemory AguaLArenaPromotionList AguaLBcePostContract AguaLBcePost
 AguaLBceState.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaMemory
 AguaLArenaPromotionList.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPromotionFuel.

Definition capacity m := Z.of_nat (List.length (words m (tier0 136))).
Definition putResult m q values := set64 m (tier0 136) q (hd (W 0) values).

(** Only the children have a fuel premise. There is no premise about the
    list interpreter, its stopping condition or the outcome of a store. *)
Inductive Walk (p:program) (kind:promotionKind) (budget:nat) (f:word) :
 nat -> mem -> word -> word -> mem -> Prop :=
 | empty : forall m o q, Walk p kind budget f O m o q m
 | more : forall n m o q cost values after final,
     (cost <= budget)%nat ->
     run p cost (elementName kind) [f;readWord m (tier0 136) o] m = Ok (values,after) ->
     Walk p kind budget f n (putResult after q values) (add o (W 1)) (add q (W 1)) final ->
     Walk p kind budget f (Datatypes.S n) m o q final.

Lemma run_more p name args m k fuel values after :
 (k <= fuel)%nat -> run p k name args m=Ok(values,after) ->
 run p fuel name args m=Ok(values,after).
Proof.
 intros Bound Run. unfold run in *.
 destruct (invoke p (exec p k) name args (State m (localsInit [])))
   as [[vs s]|e] eqn:Call; [|discriminate].
 assert (More:AguaLFuel.Extends (exec p k) (exec p fuel)).
 { intros c t out. apply (@AguaLFuel.exec_success_more p k fuel c t out Bound). }
 rewrite (@AguaLFuel.invoke_extends p _ _ More _ _ _ _ Call). exact Run.
Qed.

Lemma run_capacity p name args m k values after :
 run p k name args m=Ok(values,after) -> capacity after=capacity m.
Proof.
 unfold run.
 destruct (invoke p (exec p k) name args (State m (localsInit [])))
   as [[vs s]|e] eqn:Call; [|discriminate].
 cbn [bind]. intro Ret. injection Ret as V M. subst values after.
 pose proof (@AguaLBcePostContract.invoke_sizes p (exec p k) name args vs
   (State m (localsInit [])) s (AguaLBcePost.fsound_exec p k) Call) as Sizes.
 unfold capacity. f_equal. exact (proj2 (proj2 Sizes) (tier0 136)).
Qed.

Lemma put_capacity m q values : capacity (putResult m q values)=capacity m.
Proof.
 unfold capacity, putResult. rewrite AguaLBceState.size_set64. reflexivity.
Qed.

Lemma in_range_read m o :
 U o < capacity m -> ld64 m (tier0 136) o=Ok (readWord m (tier0 136) o).
Proof.
 unfold capacity, ld64, readWord, getD. intro Bound.
 rewrite getZ_word.
 destruct (nth_error (words m (tier0 136)) (Z.to_nat (U o))) eqn:At; [reflexivity|].
 apply nth_error_None in At. pose proof (U_range o). lia.
Qed.

Lemma advance i limit :
 U i < limit -> limit < wordModulus -> U (add i (W 1))=U i+1.
Proof.
 intros Room Small. rewrite add_unsigned, one_unsigned.
 apply Z.mod_small. pose proof (U_range i). lia.
Qed.

Local Opaque run ld64 readWord set64 U W add sub.
Theorem walk_sufficient p kind budget f n m o q final :
 Walk p kind budget f n m o q final ->
 forall len fuel,
 U len=Z.of_nat n -> capacity m < wordModulus ->
 U o+U len <= capacity m -> U q+U len <= capacity m ->
 (budget+n < fuel)%nat ->
 promoteList p kind fuel m f o len q=Ok final.
Proof.
 intro Trace.
 induction Trace as [m o q|n m o q cost values after final Cost Call Rest IH];
   intros len fuel Length Small Src Dst Fuel;
   destruct fuel as [|fuel]; try lia.
 - cbn [promoteList]. unfold X64Words.eqb. rewrite Length, zero_unsigned. reflexivity.
 - cbn [promoteList].
   assert (Nonempty:X64Words.eqb len (W 0)=false).
   { unfold X64Words.eqb. rewrite zero_unsigned. apply Z.eqb_neq. lia. }
   rewrite Nonempty, in_range_read by lia. cbn [bind].
   rewrite (run_more _ _ _ _ cost fuel _ _ ltac:(lia) Call). cbn [bind].
   pose proof (run_capacity _ _ _ _ _ _ _ Call) as Equal.
   assert (Room:bound q (words after (tier0 136))=true).
   { unfold bound. apply Z.ltb_lt. change (U q < capacity after). lia. }
   rewrite Room.
   pose proof (U_range len) as LenRange.
   apply IH.
   + rewrite sub_unsigned, one_unsigned, Z.mod_small; lia.
   + rewrite put_capacity, Equal. exact Small.
   + rewrite put_capacity, Equal, (advance o (capacity m)) by lia.
     rewrite sub_unsigned, one_unsigned, Z.mod_small; lia.
   + rewrite put_capacity, Equal, (advance q (capacity m)) by lia.
     rewrite sub_unsigned, one_unsigned, Z.mod_small; lia.
   + lia.
Qed.

Theorem list_sufficient p kind budget f n m o q final len fuel local :
 lookup p (listName kind)=Some(listDecl kind) ->
 Walk p kind budget f n m o q final ->
 U len=Z.of_nat n -> capacity m < wordModulus ->
 U o+U len <= capacity m -> U q+U len <= capacity m ->
 (budget+n < fuel)%nat ->
 invoke p (exec p fuel) (listName kind) [f;o;len;q] (State m local)
   = Ok ([W 0],State final local).
Proof.
 intros Code Trace Length Small Src Dst Fuel.
 rewrite (promote_list_execution _ _ _ _ _ _ _ _ Code). cbn [heap locals].
 rewrite (walk_sufficient _ _ _ _ _ _ _ _ _ Trace len fuel Length Small Src Dst Fuel).
 reflexivity.
Qed.
End AguaLArenaPromotionFuel.
Print Assumptions AguaLArenaPromotionFuel.list_sufficient.
