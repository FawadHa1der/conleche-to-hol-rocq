(** The only writer of array 147 is pl_put. Its body contains no
    calls. Every other reachable owner inherits the column invariant
    from the loaded heap under the reached constructor table premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSlots
  AguaLFrontIdGet AguaLPendingLqPath AguaLProtectedArray AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingTempHandles AguaLPendingTempListPiColumn
  AguaLPendingTempListPiColumnPut AguaLPendingTempListPiArgs
  AguaLPendingTempListPiArm AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSlots
  AguaLFrontIdGet AguaLPendingLqPath AguaLProtectedArray AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingTempHandles AguaLPendingTempListPiColumn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiMemo.
Local Notation P := AguaCheckerSourceProgram.

Lemma zero input pins : Column (loaded input pins).
Proof.
  intro i. unfold loaded,initialHeap,Low,readWord.
  rewrite load_heap_zero,zero_unsigned. reflexivity.
Qed.
Fixpoint tree (writer:bool) c := match c with
  | Seq a b | Ite _ a b => tree writer a && tree writer b
  | While _ a => tree writer a
  | Call _ f _ => negb writer
  | _ => writer || arraySafeb 147 (fun _ => false) c
  end.
Definition special f := String.eqb f "pl_put".
Definition check (p:program) := forallb (fun e => tree (special (fst e)) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  tree (special f) (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram U W.
Lemma primitive k c s r t :
  arraySafeb 147 (fun _ => false) c = true ->
  exec P (Datatypes.S k) c s = Ok (r,t) ->
  Column (heap s) -> Column (heap t).
Proof.
  intros Clear Run Good. apply (AguaLPendingTempListPiColumn.frame (heap s));[|exact Good].
  exact (exec_array_preserved 147 (fun _ => false) P (Datatypes.S k)
    ltac:(intros fn fd Bad;discriminate) c s r t Clear Run (tier0 147) eq_refl).
Qed.
Section Actual.
Variable fuel : nat.
Variable initial : mem.
Hypothesis Tables : AguaLPendingTempListPiArm.Tables fuel initial.
Local Notation At := (site fuel initial).
Lemma shape owner k c s : At owner k c s -> tree (special owner) c = true.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - exact (closed _ checked _ _ Lookup).
  - cbn [tree] in IH. exact (proj1 (proj1 (andb_true_iff _ _) IH)).
  - cbn [tree] in IH. exact (proj2 (proj1 (andb_true_iff _ _) IH)).
  - cbn [tree] in IH. apply andb_true_iff in IH as [Left Right]. destruct b;[exact Left|exact Right].
  - exact IH.
  - exact IH.
  - exact (closed _ checked _ _ Lookup).
Qed.
Definition Sound n := forall c owner s r t, At owner n c s -> special owner = false ->
  Column (heap s) -> exec P n c s = Ok (r,t) -> Column (heap t).
Lemma descend k owner outputs f args s values replies t :
  Sound k ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Column (heap s) -> Column (heap t).
Proof.
  intros IH Path Args Call Good.
  destruct (special f) eqn:Kind.
  { unfold special in Kind. apply String.eqb_eq in Kind. subst f.
    pose proof (AguaLPendingTempListPiArgs.path _ _ Tables _ _ _ _ Path) as Width.
    exact (AguaLPendingTempListPiColumnPut.put _ _ _ _ _ Call Good (Width eq_refl values Args)). }
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Kind Good Body).
Qed.
Lemma next k :
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Path Ordinary Good Run;
    pose proof (shape _ _ _ _ Path) as Width; rewrite Ordinary in Width;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (primitive k code s r t Width Run Good)
    end;
    rewrite exec_unroll in Run.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Column (heap mid)).
    { apply (IHc owner s flag mid (@First _ _ _ _ _ _ _ _ _ Path) Ordinary Good).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + apply (IHd owner mid r t (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) Ordinary After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t Chosen Ordinary Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t Chosen Ordinary Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Column (heap mid)).
      { apply (IHc owner s flag mid (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Ordinary Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH k ltac:(lia) (While b c) owner mid r t
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) Ordinary After Rest).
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
  - intros c name s r t _ _ _ Run. discriminate.
  - exact (next j IH).
Qed.

Lemma reached owner k c s : At owner k c s -> special owner = false -> Column initial -> Column (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup]; intros Ordinary Init.
  - exact Init.
  - exact (IH Ordinary Init).
  - exact (sound (Datatypes.S k) c owner s Normal mid
      (@First _ _ _ _ _ _ _ _ _ Parent) Ordinary (IH Ordinary Init) PrefixRun).
  - exact (IH Ordinary Init).
  - exact (IH Ordinary Init).
  - exact (sound (Datatypes.S k) c owner s Normal mid
      (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) Ordinary (IH Ordinary Init) PrefixRun).
  - pose proof (shape _ _ _ _ Parent) as Caller.
    change (negb (special owner) = true) in Caller. apply negb_true_iff in Caller.
    exact (IH Caller Init).
Qed.
End Actual.
Theorem loaded_column input pins fuel owner k c s :
  AguaLPendingTempListPiArm.Tables fuel (loaded input pins) ->
  site fuel (loaded input pins) owner k c s -> special owner = false -> Column (heap s).
Proof. intros Tables Path Outside. exact (reached _ _ Tables _ _ _ _ Path Outside (zero input pins)). Qed.
End AguaLPendingTempListPiMemo.
Print Assumptions AguaLPendingTempListPiMemo.zero
  AguaLPendingTempListPiMemo.sound
  AguaLPendingTempListPiMemo.loaded_column.
