(** Literal scratch_reset from retained ConAgua/Arena/Scratch.lean.
    Array IDs come from retained ConAgua/Layout.lean, not capacity hypotheses.
    This operation is distinct from front_reset and scratch_drop. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource
  AguaLArenaGrowZeroCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource
  AguaLArenaGrowZeroCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetCode.
Definition scratchSlots : list nat :=
  [3;5;7;9;11;13;15;17;19;21;23;26;28;30;32;34;36;38;40]%nat.
Definition scratchCounts : list Z :=
  [3;5;7;9;11;13;15;17;19;21;23;27;29;31;33;35;37;39;41].
Definition scratchLimit := W 4611686018427387904.
Definition scratchEpochStep := W 4294967296.
Definition scratchPoolBase := W 1099511627776.

Definition scratchVacB sa :=
  Seq (Assign 0 (Const (W 1)))
  (Seq (Assign 7 (Binary BAdd (Ld64T sa (Var 0) (Const (W 1))) (Const (W 2))))
  (Seq (Assign 8 (Binary BShr
    (Binary BAdd (Ld64T sa (Var 0) (Const (W 0))) (Const (W 8))) (Const (W 2))))
    (growZeroLoop sa))).
Fixpoint scratchVacS arrays := match arrays with
  | [] => Skip
  | sa :: rest => Seq (scratchVacB sa) (scratchVacS rest)
  end.
Definition scratchVac := mapS Datatypes.S (scratchVacS scratchSlots).
Definition scratchHead :=
  Seq (Assign 1 (Ld64 1 (Const (W 62))))
  (Ite (Compare Ule (Const scratchLimit) (Var 1))
    (Seq scratchVac (St64 1 (Const (W 62)) (Const (W 0)))) Skip).
Fixpoint scratchZeroCtl controls tail := match controls with
  | [] => tail
  | address :: rest => Seq (St64 1 (Const (W address)) (Const (W 0)))
      (scratchZeroCtl rest tail)
  end.
Definition scratchFinishTop :=
  Seq (Ite (Compare Ne (Var 0) (Const (W 0)))
    (St64 1 (Const (W 0)) (Const scratchPoolBase))
    (St64 1 (Const (W 0)) (Ld64 62 (Const (W 0)))))
    (Return [Const (W 0)]).
Definition scratchTop :=
  Seq (Assign 2 (Ld64 1 (Const (W 0))))
  (Seq (Ite (Compare Eq (Binary BShr (Var 2) (Const (W 40))) (Const (W 0)))
    (St64 62 (Const (W 0)) (Var 2)) Skip) scratchFinishTop).
Definition scratchTail :=
  Seq (Assign 1 (Ld64 1 (Const (W 62))))
  (Seq (St64 1 (Const (W 62)) (Binary BAdd (Var 1) (Const scratchEpochStep)))
  (Seq (St64 1 (Const (W 1)) (Var 0))
    (scratchZeroCtl scratchCounts scratchTop))).
Definition exactScratchReset := FunDecl 1 16 (Seq scratchHead scratchTail).
Theorem scratch_table_census : List.length scratchSlots=19%nat /\
  List.length scratchCounts=19%nat.
Proof. split; reflexivity. Qed.
End AguaLArenaScratchResetCode.
