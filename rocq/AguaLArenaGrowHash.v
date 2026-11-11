(** All four actual growth hash blocks: fingerprint, exact nullary, unary,
    and packed pair keys. Their FNV instructions are explicit source expressions. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowHash.
Inductive growHashKind := Fingerprint | ExactZero | ExactWord | ExactPair.
Definition fnvSeed := W 14695981039346656037.
Definition fnvPrime := W 1099511628211.
Definition fnvWord w := mul (evalBin BXor fnvSeed w) fnvPrime.
Definition fnvPair a b := mul (evalBin BXor (fnvWord a) b) fnvPrime.
Definition hashLow w := evalBin BAnd w (W 4294967295).
Definition hashHigh w := evalBin BShr w (W 32).
Definition growthHash kind q := match kind with
| Fingerprint=>q | ExactZero=>fnvSeed | ExactWord=>fnvWord q | ExactPair=>fnvPair (hashLow q) (hashHigh q) end.
Definition fnvWordExpr e := Binary BMul (Binary BXor (Const fnvSeed) e) (Const fnvPrime).
Definition fnvPairExpr a b := Binary BMul (Binary BXor (fnvWordExpr a) b) (Const fnvPrime).
Definition growHashCode kind := match kind with
| Fingerprint=>Assign 11 (Var 10)
| ExactZero=>Seq (Assign 15 (Const fnvSeed)) (Assign 11 (Var 15))
| ExactWord=>Seq (Assign 15 (Var 10)) (Seq (Assign 16 (fnvWordExpr (Var 15))) (Assign 11 (Var 16)))
| ExactPair=>Seq (Assign 15 (Binary BAnd (Var 10) (Const (W 4294967295))))
    (Seq (Assign 16 (Binary BShr (Var 10) (Const (W 32))))
      (Seq (Assign 17 (fnvPairExpr (Var 15) (Var 16))) (Assign 11 (Var 17)))) end.
Definition growHashState kind s := match kind with
| Fingerprint=>setLoc s 11 (locals s 10)
| ExactZero=>setLoc (setLoc s 15 fnvSeed) 11 fnvSeed
| ExactWord=>setLoc (setLoc (setLoc s 15 (locals s 10)) 16 (fnvWord (locals s 10))) 11 (fnvWord (locals s 10))
| ExactPair=>setLoc (setLoc (setLoc (setLoc s 15 (hashLow (locals s 10))) 16 (hashHigh (locals s 10)))
    17 (fnvPair (hashLow (locals s 10)) (hashHigh (locals s 10))))
    11 (fnvPair (hashLow (locals s 10)) (hashHigh (locals s 10))) end.
Local Opaque U W mul.
Theorem grow_hash_run p k kind s : step p k (growHashCode kind) s=Ok (Normal,growHashState kind s).
Proof. destruct kind; reflexivity. Qed.
Theorem grow_hash_value kind s : locals (growHashState kind s) 11=growthHash kind (locals s 10).
Proof. destruct kind; reflexivity. Qed.
Theorem grow_hash_heap kind s : heap (growHashState kind s)=heap s.
Proof. destruct kind; reflexivity. Qed.
Theorem grow_hash_other kind s j : j<>11%nat -> j<>15%nat -> j<>16%nat -> j<>17%nat ->
  locals (growHashState kind s) j=locals s j.
Proof.
  intros Hash A B C; destruct kind; cbn [growHashState setLoc locals];
    rewrite ?(proj2 (Nat.eqb_neq j 11) Hash),?(proj2 (Nat.eqb_neq j 15) A),
      ?(proj2 (Nat.eqb_neq j 16) B),?(proj2 (Nat.eqb_neq j 17) C); reflexivity.
Qed.
Print Assumptions grow_hash_run.
End AguaLArenaGrowHash.
