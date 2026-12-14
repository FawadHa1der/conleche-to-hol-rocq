(** Exact recursive control of both calls to the pinned rom_names_to.
    Each positive iteration calls the actual inlined rom_name at the
    smaller depth, checks the store in its resulting heap, then recurses
    at that same depth. The second traversal restarts at the original
    depth and uses the cursor returned by the first. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLModeDispatch AguaLCheckModeProgram AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLRomNameCode AguaCheckerInlinedPart045
  AguaCheckerInlinedProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLModeDispatch AguaLCheckModeProgram AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLRomNameCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedNames.

Lemma traversal_definition :
  AguaCheckerInlinedFn1457 = exactRomNames "rom_names_to" "rom_name".
Proof. reflexivity. Qed.
Lemma traversal_lookup :
  lookup AguaCheckerInlinedProgram "rom_names_to" = Some AguaCheckerInlinedFn1457.
Proof. reflexivity. Qed.

Definition oneName k start m :=
  run AguaCheckerInlinedProgram k "rom_name" [start] m.
Definition nameCursor (values : list word) := hd (W 0) (tl values).
Definition vectorStore m base values :=
  set64 m (tier0 128) base (hd (W 0) values).
Definition singleton (r : result (word * mem)) :=
  match r with
  | Ok (v,m) => Ok ([v],m)
  | Error e => Error e
  end.

Fixpoint walkNames k start count base m : result (word * mem) :=
  match k with
  | O => Error OutOfFuel
  | Datatypes.S n =>
      if eqb count (W 0) then Ok (start,m) else
      match oneName n start m with
      | Error e => Error e
      | Ok (values,m') =>
          if bound base (words m' (tier0 128)) then
            walkNames n (nameCursor values) (sub count (W 1)) (add base (W 1))
              (vectorStore m' base values)
          else Error OutOfBounds
      end
  end.

Definition recurArgs := [Var 0; Binary BSub (Var 1) (Const (W 1));
  Binary BAdd (Var 2) (Const (W 1))].
Definition recur := Seq (Call [4%nat] "rom_names_to" recurArgs) (Return [Var 4]).
Definition storeRest := Seq (St64 128 (Var 2) (Var 3)) recur.
Definition traversalState start count base m := State m (localsInit [start;count;base]).
Definition afterRead start count base values m :=
  setLocs (traversalState start count base m) [3%nat;0%nat] values.

Local Opaque AguaCheckerInlinedProgram AguaCheckerInlinedFn1457
  U W eqb sub add bound set64.

Lemma resume_cursor k s r :
  bodyResult (resume AguaCheckerInlinedProgram k [4%nat] (Return [Var 4]) s
    (singleton r)) = singleton r.
Proof. destruct r as [[cursor m]|e]; reflexivity. Qed.

Lemma checked_vector k start count base values m :
  let next := afterRead start count base values m in
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k) storeRest next =
    if bound base (words m (tier0 128)) then
      resume AguaCheckerInlinedProgram k [4%nat] (Return [Var 4])
        (setHeap next (vectorStore m base values))
        (run AguaCheckerInlinedProgram k "rom_names_to"
          [nameCursor values;sub count (W 1);add base (W 1)] (vectorStore m base values))
    else Error OutOfBounds.
Proof.
  intro next. unfold storeRest.
  change (bind (if bound base (words m (tier0 128))
    then Ok (Normal,setHeap next (vectorStore m base values))
    else Error OutOfBounds)
    (fun out => let '(r,t) := out in match r with
      | Normal => step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k) recur t
      | _ => Ok (r,t) end) =
    if bound base (words m (tier0 128)) then
      resume AguaCheckerInlinedProgram k [4%nat] (Return [Var 4])
        (setHeap next (vectorStore m base values))
        (run AguaCheckerInlinedProgram k "rom_names_to"
          [nameCursor values;sub count (W 1);add base (W 1)] (vectorStore m base values))
    else Error OutOfBounds).
  destruct (bound base (words m (tier0 128))); [|reflexivity].
  exact (call_resume AguaCheckerInlinedProgram k [4%nat] "rom_names_to"
    recurArgs (Return [Var 4]) (setHeap next (vectorStore m base values))
    [nameCursor values; sub count (W 1); add base (W 1)] eq_refl).
Qed.

Lemma traversal_step k start count base m :
  run AguaCheckerInlinedProgram (Datatypes.S k) "rom_names_to" [start;count;base] m =
    if eqb count (W 0) then Ok ([start],m) else
      bodyResult (resume AguaCheckerInlinedProgram k [3%nat;0%nat] storeRest
        (traversalState start count base m) (oneName k start m)).
Proof.
  rewrite (@run_lookup _ _ _ _ _ _ traversal_lookup), traversal_definition, exec_unroll.
  change (bodyResult (step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
    (Seq (Ite (Compare Eq (Var 1) (Const (W 0))) (Return [Var 0]) Skip)
      (Seq (Call [3%nat;0%nat] "rom_name" [Var 0]) storeRest))
    (traversalState start count base m)) =
    if eqb count (W 0) then Ok ([start],m) else
      bodyResult (resume AguaCheckerInlinedProgram k [3%nat;0%nat] storeRest
        (traversalState start count base m) (oneName k start m))).
  cbn [step evalC evalE evalCmp bind].
  change (locals (traversalState start count base m) 1%nat) with count.
  destruct (eqb count (W 0)); [reflexivity|].
  exact (f_equal bodyResult (call_resume AguaCheckerInlinedProgram k [3%nat;0%nat]
    "rom_name" [Var 0] storeRest (traversalState start count base m) [start] eq_refl)).
Qed.

Theorem run_names k start count base m :
  run AguaCheckerInlinedProgram k "rom_names_to" [start;count;base] m =
    singleton (walkNames k start count base m).
Proof.
  revert start count base m. induction k as [|k IH]; intros start count base m.
  - rewrite (@run_lookup _ _ _ _ _ _ traversal_lookup). reflexivity.
  - rewrite traversal_step. cbn [walkNames].
    destruct (eqb count (W 0)); [reflexivity|].
    destruct (oneName k start m) as [[values m']|e]; [|reflexivity].
    change (bodyResult (step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
      storeRest (afterRead start count base values m')) =
      singleton (if bound base (words m' (tier0 128)) then
        walkNames k (nameCursor values) (sub count (W 1)) (add base (W 1))
          (vectorStore m' base values) else Error OutOfBounds)).
    rewrite checked_vector. destruct (bound base (words m' (tier0 128))); [|reflexivity].
    rewrite IH. apply resume_cursor.
Qed.

Definition secondArgs := [Var 0; Const (W 16); Const (W 55)].
Definition afterSecond := match afterFirst with Seq _ tail => tail | _ => Skip end.
Lemma second_call :
  afterFirst = Seq (Call [0%nat] "rom_names_to" secondArgs) afterSecond.
Proof. reflexivity. Qed.

Definition reservedWalk input pins k :=
  match walkNames k (W 0) (W 51) (W 1) (presized input pins) with
  | Error e => Error e
  | Ok (pos,m') =>
    bodyResult (resume AguaCheckerInlinedProgram k [0%nat] afterSecond
      (setLoc (State m' (localsInit [])) 0 pos)
      (singleton (walkNames k pos (W 16) (W 55) m')))
  end.

Local Opaque afterFirst afterSecond presized.
Theorem both_traversals input pins k :
  reservedResult input pins k = reservedWalk input pins k.
Proof.
  unfold reservedResult, firstTraversal, reservedWalk.
  rewrite run_names.
  destruct (walkNames k (W 0) (W 51) (W 1) (presized input pins))
    as [[pos m']|e]; [|reflexivity].
  rewrite second_call.
  change (bodyResult (step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
    (Seq (Call [0%nat] "rom_names_to" secondArgs) afterSecond)
    (setLoc (State m' (localsInit [])) 0 pos)) =
    bodyResult (resume AguaCheckerInlinedProgram k [0%nat] afterSecond
      (setLoc (State m' (localsInit [])) 0 pos)
      (singleton (walkNames k pos (W 16) (W 55) m')))).
  rewrite (call_resume AguaCheckerInlinedProgram k [0%nat] "rom_names_to" secondArgs
    afterSecond (setLoc (State m' (localsInit [])) 0 pos) [pos;W 16;W 55] eq_refl).
  now rewrite run_names.
Qed.

Definition walkContinuation input pins s k :=
  mapResult firstResult (bodyResult
    (resume AguaCheckerInlinedProgram (Datatypes.S k) [2%nat] internTail
      (internEntry input pins s) (reservedWalk input pins k))).
Corollary checker_traversals input pins s k :
  nameContinuation input pins s k = walkContinuation input pins s k.
Proof. unfold nameContinuation, walkContinuation. now rewrite both_traversals. Qed.

End AguaLCheckLoadedNames.
Print Assumptions AguaLCheckLoadedNames.run_names.
Print Assumptions AguaLCheckLoadedNames.both_traversals.
Print Assumptions AguaLCheckLoadedNames.checker_traversals.
