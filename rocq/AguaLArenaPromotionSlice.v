(** The allocating caller from ConAgua/Arena/Promote.lean, lines 529–538.
    [sliceKind] follows the literal fallback for all tags other than 0 and 1.
    The allocation frame holds immediately before the list call. Establishing
    the final EREC frame requires the element promoters' own memory laws. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLErecAlloc AguaLErecAllocMeaning
  AguaLArenaPromotionList AguaCheckerSourcePart042.
Import ListNotations X64Words AguaL AguaLErecAlloc AguaLErecAllocMeaning
  AguaLArenaPromotionList.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPromotionSlice.

Definition sliceKind tag :=
  if X64Words.eqb tag (W 0) then Names
  else if X64Words.eqb tag (W 1) then Levels else Expressions.

Definition sliceBranch kind :=
  Seq (Call [5%nat] (listName kind) [Var 1; Var 2; Var 3; Var 4]) (Return [Var 4]).
Definition sliceBody :=
  Seq (Call [4%nat] "erec_alloc" [Var 3])
  (Seq (Ite (Compare Eq (Var 0) (Const (W 0))) (sliceBranch Names) Skip)
  (Seq (Ite (Compare Eq (Var 0) (Const (W 1))) (sliceBranch Levels) Skip)
    (sliceBranch Expressions))).

Lemma slice_literal : AguaCheckerSourceFn1356 = FunDecl 4 6 sliceBody.
Proof. reflexivity. Qed.

Local Opaque U W run promoteList.

Theorem promote_slice_execution p fuel s tag f o len :
  lookup p "promote_slice" = Some AguaCheckerSourceFn1356 ->
  lookup p (listName (sliceKind tag)) = Some (listDecl (sliceKind tag)) ->
  invoke p (exec p (Datatypes.S fuel)) "promote_slice" [tag; f; o; len] s =
  match run p fuel "erec_alloc" [len] (heap s) with
  | Error e => Error e
  | Ok (values, after) =>
    let q := hd (W 0) values in
    match promoteList p (sliceKind tag) fuel after f o len q with
    | Ok m => Ok ([q], State m (locals s))
    | Error e => Error e
    end
  end.
Proof.
  intros Lookup Code.
  unfold invoke at 1; rewrite Lookup, slice_literal.
  cbn [exec body sliceBody step evalArgs evalE bind locals localsInit nth].
  rewrite invoke_from_run; cbn [heap].
  destruct (run p fuel "erec_alloc" [len] (heap s)) as [[values after]|error];
    cbn [step evalC evalCmp evalE bind setLocs setLoc locals localsInit nth Nat.eqb]; [|reflexivity].
  revert Code; unfold sliceKind.
  destruct (X64Words.eqb tag (W 0));
    cbn [step evalC evalCmp evalE bind setLocs setLoc locals localsInit nth Nat.eqb].
  2: destruct (X64Words.eqb tag (W 1)).
  all: intro Code;
    cbn [step sliceBranch evalC evalCmp evalArgs evalE bind setLocs setLoc locals localsInit nth Nat.eqb].
  all: match goal with
    | |- context[promoteList ?prog ?kind ?k ?m ?fv ?off ?sz ?q] =>
      rewrite (promote_list_execution prog kind k _ fv off sz q Code);
      cbn [heap setLoc];
      destruct (promoteList prog kind k m fv off sz q); reflexivity
    end.
Qed.

(** [Outcome] supplies the old CTL[129], a checked non-wrapping interval,
    the incremented top and the allocator's entire frame. The two nested
    invocations and the length bound follow from one successful outer call. *)
Theorem promote_slice_success p totalFuel s tag f o len values final :
  lookup p "promote_slice" = Some AguaCheckerSourceFn1356 ->
  lookup p "erec_alloc" = Some allocFunction ->
  lookup p (listName (sliceKind tag)) = Some (listDecl (sliceKind tag)) ->
  PoolSmall (heap s) ->
  invoke p (exec p totalFuel) "promote_slice" [tag; f; o; len] s = Ok (values, final) ->
  locals final = locals s /\
  exists fuel q middle,
    totalFuel = Datatypes.S fuel /\ values = [q] /\ U len < Z.of_nat fuel /\
    invoke p (exec p fuel) "erec_alloc" [len]
      (State (heap s) (localsInit [tag; f; o; len])) = Ok ([q], middle) /\
    Outcome (heap s) len q (heap middle) /\
    invoke p (exec p fuel) (listName (sliceKind tag)) [f; o; len; q] (setLoc middle 4 q) =
      Ok ([W 0], State (heap final) (locals (setLoc middle 4 q))) /\
    promoteList p (sliceKind tag) fuel (heap middle) f o len q = Ok (heap final).
Proof.
  intros Lookup AllocCode Code Small Run.
  destruct totalFuel as [|fuel]; [unfold invoke in Run; rewrite Lookup in Run; discriminate|].
  rewrite (promote_slice_execution p fuel s tag f o len Lookup Code) in Run.
  destruct (run p fuel "erec_alloc" [len] (heap s)) as [[returned after]|error] eqn:Allocate;
    [|discriminate].
  set (initial := State (heap s) (localsInit [tag; f; o; len])).
  set (middle := State after (locals initial)).
  assert (Call : invoke p (exec p fuel) "erec_alloc" [len] initial = Ok (returned, middle)).
  { rewrite invoke_from_run. change (heap initial) with (heap s). rewrite Allocate; reflexivity. }
  destruct (AguaLErecAllocMeaning.meaning p fuel "erec_alloc" initial len returned middle
    AllocCode Small Call) as [_ [q [Values Frame]]].
  subst returned; cbn [hd] in Run.
  destruct (promoteList p (sliceKind tag) fuel after f o len q) as [m|error] eqn:Walk;
    [|discriminate].
  injection Run as Returned Final; subst values final.
  split; [reflexivity|exists fuel,q,middle].
  split; [reflexivity|split; [reflexivity|split]].
  - exact (promote_list_fuel p (sliceKind tag) fuel after f o len q m Walk).
  - split; [exact Call|split; [exact Frame|split; [|exact Walk]]].
    rewrite (promote_list_execution p (sliceKind tag) fuel (setLoc middle 4 q) f o len q Code).
    change (heap (setLoc middle 4 q)) with after; rewrite Walk; reflexivity.
Qed.

End AguaLArenaPromotionSlice.
Print Assumptions AguaLArenaPromotionSlice.slice_literal.
Print Assumptions AguaLArenaPromotionSlice.promote_slice_execution.
Print Assumptions AguaLArenaPromotionSlice.promote_slice_success.
