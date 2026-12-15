(** A tagged abort of the pending traversal comes from a particular
    check_pending invocation. The earlier successful items thread their
    real heaps into that call. The loop's own guard aborts with zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat
  Arith.Wf_nat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandleBitOps AguaLFrontSourceLinePhysical AguaLDriverErrorObservation
  AguaLPendingRange AguaCheckerSourceProgram AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandleBitOps AguaLFrontSourceLinePhysical AguaLDriverErrorObservation
  AguaLPendingRange.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAbortRange.

Lemma nonzero code : checker_error_tag code <> W 0 -> code <> W 0.
Proof. intros Tag Zero. subst code. apply Tag. vm_compute. reflexivity. Qed.

Lemma abort_body p interpreter name fd args s code :
  lookup p name = Some fd ->
  invoke p interpreter name args s = Error (Aborted code) ->
  interpreter (body fd) (State (heap s) (localsInit args)) = Error (Aborted code).
Proof.
  intro Lookup. unfold invoke. rewrite Lookup.
  destruct (interpreter (body fd) (State (heap s) (localsInit args))) as [[sig t]|err];
    cbn [bind]; intro Run; [discriminate|].
  injection Run as Same. subst err. reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram U W add X64Words.eqb invoke.

Lemma go_abort fuel index limit tag s code :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending_go" [index;limit;tag] s = Error (Aborted code) ->
  index <> limit /\
  exists k start, fuel = Datatypes.S k /\ heap start = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending_next" [index;limit;tag] start = Error (Aborted code).
Proof.
  intro Call. pose proof (abort_body _ _ _ _ _ _ _ go_lookup Call) as Run.
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [AguaCheckerSourceFn0226 body step evalC evalCmp evalE evalArgs bind
       heap locals localsInit nth] in Run.
  destruct (X64Words.eqb index limit) eqn:Same;
    cbn [step evalE evalArgs bind heap locals localsInit nth] in Run; [discriminate|].
  apply X64Words.eqb_false in Same.
  match type of Run with
  | context [invoke _ ?interpreter "check_pending_next" ?args ?start] =>
    change interpreter with (exec AguaCheckerSourceProgram k) in Run;
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending_next" args start) as [[values final]|err] eqn:Next;
    cbn [bind step evalE evalArgs] in Run; [discriminate|]
  end.
  injection Run as Cause. subst err. split; [exact Same|].
  exists k, (State (heap s) (localsInit [index;limit;tag])).
  split; [reflexivity|]. split; [reflexivity|exact Next].
Qed.

Lemma next_abort fuel index limit tag s code :
  code <> W 0 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending_next" [index;limit;tag] s = Error (Aborted code) ->
  U index < 4611686018427387904 /\
  exists k start, fuel = Datatypes.S k /\ heap start = heap s /\
    (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending" [index;tag] start = Error (Aborted code) \/
     exists returned middle resume,
       invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
         "check_pending" [index;tag] start = Ok (returned,middle) /\
       heap resume = heap middle /\
       invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
         "check_pending_go" [add index (W 1);limit;tag] resume = Error (Aborted code)).
Proof.
  intros Nonzero Call. pose proof (abort_body _ _ _ _ _ _ _ next_lookup Call) as Run.
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [AguaCheckerSourceFn0227 body step evalC evalCmp evalE evalArgs bind
       heap locals localsInit nth] in Run.
  destruct (U (W 4611686018427387904) <=? U index) eqn:Guard;
    cbn [step evalE evalArgs bind heap locals localsInit nth] in Run.
  { exfalso. apply Nonzero. injection Run as Cause. symmetry. exact Cause. }
  apply Z.leb_gt in Guard.
  rewrite word_constant_value in Guard by (unfold wordModulus; lia).
  split; [exact Guard|].
  match type of Run with
  | context [invoke _ ?interpreter "check_pending" [index;tag] ?start] =>
    change interpreter with (exec AguaCheckerSourceProgram k) in Run;
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending" [index;tag] start) as [[returned middle]|err] eqn:Item;
    cbn [bind] in Run
  end.
  - pose proof (@invoke_locals _ _ _ _ _ _ _ Item) as Frame.
    cbn [setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs evalBin bind] in Run.
    rewrite Frame in Run. cbn [locals localsInit nth] in Run.
    match type of Run with
    | context [invoke _ ?interpreter "check_pending_go" [add index (W 1);limit;tag] ?resume] =>
      change interpreter with (exec AguaCheckerSourceProgram k) in Run;
      destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "check_pending_go" [add index (W 1);limit;tag] resume) as [[more last]|err] eqn:Recursive;
      cbn [bind step evalArgs evalE] in Run; [discriminate|]
    end.
    injection Run as Cause. subst err.
    exists k, (State (heap s) (localsInit [index;limit;tag])).
    split; [reflexivity|]. split; [reflexivity|]. right.
    exists returned, middle, (setLocs middle [3%nat] returned).
    split; [exact Item|]. split; [reflexivity|exact Recursive].
  - injection Run as Cause. subst err.
    exists k, (State (heap s) (localsInit [index;limit;tag])).
    split; [reflexivity|]. split; [reflexivity|]. left. exact Item.
Qed.

(** One go and one next invocation consume two units of recursive depth
    before each item check. The recursive suffix starts with that same
    reduced fuel, since a completed item returns to next. *)
Theorem bounded fuel tag code :
  code <> W 0 ->
  forall index limit s,
  (index <= limit)%nat -> Z.of_nat limit < wordModulus ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending_go" [W (Z.of_nat index);W (Z.of_nat limit);tag] s = Error (Aborted code) ->
  exists i k at_failure,
    (index <= i < limit)%nat /\
    Z.of_nat i < 4611686018427387904 /\
    (fuel = k + 2 * (i - index + 1))%nat /\
    Ordered tag index i (heap s) (heap at_failure) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending" [W (Z.of_nat i);tag] at_failure = Error (Aborted code).
Proof.
  intro Nonzero. induction fuel using lt_wf_ind.
  intros index limit s Bound Fits Call.
  destruct (go_abort _ _ _ _ _ _ Call) as [Distinct (n & loop & Fuel & Start & Next)].
  assert (Before : (index < limit)%nat).
  { destruct (Nat.eq_dec index limit) as [E|E]; [subst limit; contradiction|lia]. }
  destruct (next_abort _ _ _ _ _ _ Nonzero Next)
    as [Small (k & start & Depth & Heap & Result)].
  rewrite word_constant_value in Small by lia.
  destruct Result as [Here|(returned & middle & resume & Item & Resume & Recursive)].
  - exists index,k,start. split; [lia|]. split; [exact Small|]. split; [lia|].
    split; [rewrite Heap, Start; constructor|exact Here].
  - rewrite line_natural_next in Recursive.
    replace (index + 1)%nat with (Datatypes.S index) in Recursive by lia.
    destruct (H k ltac:(lia) (Datatypes.S index) limit resume ltac:(lia) Fits Recursive)
      as (i & depth & failure & Inside & Guard & Cost & Tail & Later).
    exists i,depth,failure. split; [lia|]. split; [exact Guard|]. split; [lia|].
    split; [|exact Later].
    eapply AguaLPendingRange.next with (fuel:=k) (start:=start)
      (returned:=returned) (middle:=middle).
    + lia.
    + exact Small.
    + rewrite Heap. exact Start.
    + exact Item.
    + rewrite <- Resume. exact Tail.
Qed.

Theorem complete fuel count tag s code :
  checker_error_tag code <> W 0 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending_go" [W 0;count;tag] s = Error (Aborted code) ->
  exists i k at_failure,
    Z.of_nat i < U count /\
    Z.of_nat i < 4611686018427387904 /\
    (fuel = k + 2 * (i + 1))%nat /\
    Ordered tag 0 i (heap s) (heap at_failure) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending" [W (Z.of_nat i);tag] at_failure = Error (Aborted code).
Proof.
  intros Tag Call. pose proof (U_range count) as Fits.
  set (n := Z.to_nat (U count)).
  assert (Size : Z.of_nat n = U count) by (unfold n; rewrite Z2Nat.id by lia; reflexivity).
  assert (Run : invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending_go" [W (Z.of_nat 0);W (Z.of_nat n);tag] s = Error (Aborted code)).
  { rewrite Size, W_U. exact Call. }
  destruct (bounded fuel tag code (nonzero code Tag) 0%nat n s ltac:(lia) ltac:(lia) Run)
    as (i & k & at_failure & Inside & Guard & Cost & Prior & Failure).
  exists i,k,at_failure. split; [lia|]. split; [exact Guard|]. split; [lia|].
  exact (conj Prior Failure).
Qed.

End AguaLPendingAbortRange.
Print Assumptions AguaLPendingAbortRange.complete.
