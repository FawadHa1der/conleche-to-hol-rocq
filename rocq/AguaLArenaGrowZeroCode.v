(** Exact kzeroLs source block from pinned Arena/ConsLib.lean: each
    iteration clears eight words and advances its cursor/count locals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroCode.
Definition zeroAddress n := if Nat.eqb n 0 then Var 7 else Binary BAdd (Var 7) (Const (W (Z.of_nat n))).
Definition zeroAddressWord x n := if Nat.eqb n 0 then x else add x (W (Z.of_nat n)).
Fixpoint zeroStatements sa offsets tail := match offsets with
| []=>tail|n::ns=>Seq (St64T sa (Var 0) (zeroAddress n) (Const (W 0))) (zeroStatements sa ns tail) end.
Fixpoint zeroStoresMem sa m tier x offsets := match offsets with
| []=>m | n::ns=>zeroStoresMem sa (set64 m (tierA sa tier) (zeroAddressWord x n) (W 0)) tier x ns end.
Definition zeroOffsets := [0%nat;1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat].
Definition zeroAdvance := Seq (Assign 7 (Binary BAdd (Var 7) (Const (W 8))))
  (Assign 8 (Binary BSub (Var 8) (Const (W 1)))).
Definition growZeroBody sa := zeroStatements sa zeroOffsets zeroAdvance.
Definition growZeroLoop sa := While (Compare Ne (Var 8) (Const (W 0))) (growZeroBody sa).
Definition growZeroStep sa s := setLoc (setLoc (setHeap s
  (zeroStoresMem sa (heap s) (locals s 0) (locals s 7) zeroOffsets)) 7 (add (locals s 7) (W 8)))
  8 (sub (locals s 8) (W 1)).
Theorem zero_address_eval n s : evalE (zeroAddress n) s=Ok (zeroAddressWord (locals s 7) n).
Proof. unfold zeroAddress,zeroAddressWord; destruct (Nat.eqb n 0); reflexivity. Qed.
End AguaLArenaGrowZeroCode.
