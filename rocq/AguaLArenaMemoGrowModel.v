(** Exact fixed-width region growth model, including capacity/zero guards
    and physical region-header/control-count installation. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowModel.
Definition memoGrowMemory schema m epoch base count live :=
  set64 (set64 (set64 (set64 m (tier0 (memoArray schema)) (W 0) epoch)
    (tier0 (memoArray schema)) (W 1) base) (tier0 (memoArray schema)) (W 2) count)
    (tier0 1) (add (memoControl schema) (W 1)) live.
Definition memoGrowAt schema epoch base count m : option (mem*word) :=
  if eqb (mul count (W 2)) (W 0) then None
  else if U (evalBin BShr (len64 m (tier0 (memoArray schema))) (W 2)) <? U (add (add base count) (mul count (W 2))) then None
  else match memoRehash (memoArray schema) epoch (add base count) (mul count (W 2)) base (W 0) m with
  | None=>None
  | Some(m',live)=>Some(memoGrowMemory schema m' epoch (add base count) (mul count (W 2)) live,live)
  end.
End AguaLArenaMemoGrowModel.
