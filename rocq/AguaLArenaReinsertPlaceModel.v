(** Independent kplaceW physical model, with displaced marked values and
    keys read from the original destination before either is overwritten. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowUpModel AguaLArenaGrowSweepModel.
Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowUpModel AguaLArenaGrowSweepModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPlaceModel.
Definition reinsertPlacement a ob i j v q m :=
  if eqb j i then (set64 m a (add ob (mul i (W 2))) v,W 0)
  else let old:=upRead m a ob j in let key:=sweepKey a ob j m in
    let placed:=set64 (set64 m a (add ob (mul j (W 2))) v) a (add (add ob (mul j (W 2))) (W 1)) q in
    if halfModulus<=?U old then
      (set64 (set64 placed a (add ob (mul i (W 2))) old) a (add (add ob (mul i (W 2))) (W 1)) key,old)
    else (set64 placed a (add ob (mul i (W 2))) (W 0),W 0).
Definition reinsertPlacementAt sa s := reinsertPlacement (tierA sa (locals s 0)) (locals s 5)
  (locals s 3) (locals s 12) (locals s 9) (locals s 10) (heap s).
End AguaLArenaReinsertPlaceModel.
