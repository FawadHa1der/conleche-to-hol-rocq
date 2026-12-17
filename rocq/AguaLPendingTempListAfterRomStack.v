(** The loader initially zeroes all of array 138. At each later
    reachable point every cell is still narrow, including cells not
    currently in the stack. No claim about stack shape is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSlots
  AguaLFrontIdGet AguaLPendingLqPath AguaLProtectedArray AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingTempHandles AguaLPendingTempListAfterRomRead
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSlots
  AguaLFrontIdGet AguaLPendingLqPath AguaLProtectedArray AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterRomStack.
Local Notation P := AguaCheckerSourceProgram.
Definition Narrow m := forall i, Low (readWord m (tier0 138) i).
Lemma zero input pins : Narrow (loaded input pins).
Proof.
  intro i. unfold loaded,initialHeap,Low,readWord.
  rewrite load_heap_zero,zero_unsigned. reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram U W set64.
Lemma read m i v : Narrow m -> ld64 m (tier0 138) i = Ok v -> Low v.
Proof.
  intros Width Load. rewrite <- (front_id_ld64 _ _ _ _ Load). exact (Width i).
Qed.
Lemma store m i x : Low x -> Narrow m -> Narrow (set64 m (tier0 138) i x).
Proof.
  intros Small Before j. rewrite read_word_set64.
  match goal with
  | |- Low (if ?b then _ else _) => destruct b; [exact Small|exact (Before j)]
  end.
Qed.
Lemma primitive k c s r t :
  AguaLPendingTempListAfterRomRead.Primitive c s ->
  exec P (Datatypes.S k) c s = Ok (r,t) ->
  Narrow (heap s) -> Narrow (heap t).
Proof.
  intros [Clear|(j & e & -> & Small)] Run Good.
  - intro i. unfold readWord. rewrite (exec_array_preserved 138 (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Clear Run (tier0 138) eq_refl).
    exact (Good i).
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [idx [_ Rest]]. destruct (bind_ok Rest) as [v [Eval Done]].
    destruct (bound idx (words (heap s) (tier0 138)));[|discriminate Done].
    injection Done as Signal Last. subst t. exact (store _ _ _ (Small v Eval) Good).
Qed.
Section Actual.
Variable fuel : nat.
Variable initial : mem.
Local Notation At := (site fuel initial).
Definition Sound n := forall c owner s r t, At owner n c s ->
  Narrow (heap s) -> exec P n c s = Ok (r,t) -> Narrow (heap t).
Lemma descend k owner outputs f args s values replies t :
  Sound k ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Narrow (heap s) -> Narrow (heap t).
Proof.
  intros IH Path Args Call Good.
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
Qed.
Lemma next k :
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Path Good Run;
    pose proof (AguaLPendingTempListAfterRomRead.path _ _ _ _ _ _ Path) as Width;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (primitive k code s r t Width Run Good)
    end;
    rewrite exec_unroll in Run.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Narrow (heap mid)).
    { apply (IHc owner s flag mid (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + apply (IHd owner mid r t (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t Chosen Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Narrow (heap mid)).
      { apply (IHc owner s flag mid (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH k ltac:(lia) (While b c) owner mid r t
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (descend _ _ _ _ _ _ _ _ _ (IH k ltac:(lia)) Path Args Call Good).
Qed.

Lemma sound : forall k, Sound k.
Proof.
  intro k. induction k as [k IH] using lt_wf_ind.
  destruct k as [|j].
  - intros c name s r t _ _ Run. discriminate.
  - exact (next j IH).
Qed.

Lemma reached owner k c s : At owner k c s -> Narrow initial -> Narrow (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Init.
  - exact Init.
  - exact (IH Init).
  - exact (sound (Datatypes.S k) c owner s Normal mid
      (@First _ _ _ _ _ _ _ _ _ Parent) (IH Init) PrefixRun).
  - exact (IH Init).
  - exact (IH Init).
  - exact (sound (Datatypes.S k) c owner s Normal mid
      (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) (IH Init) PrefixRun).
  - exact (IH Init).
Qed.
End Actual.
Theorem loaded_stack input pins fuel owner k c s :
  site fuel (loaded input pins) owner k c s -> Narrow (heap s).
Proof. intro Path. exact (reached _ _ _ _ _ _ Path (zero input pins)). Qed.
End AguaLPendingTempListAfterRomStack.
Print Assumptions AguaLPendingTempListAfterRomStack.zero
  AguaLPendingTempListAfterRomStack.sound
  AguaLPendingTempListAfterRomStack.loaded_stack.
