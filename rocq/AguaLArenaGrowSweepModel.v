(** Independent finite top-down sweep model, using the pinned slot-growth
    placement, concrete hash and nonwrapping upward probe operations. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowMarks
  AguaLArenaGrowHash AguaLArenaGrowUpModel AguaLArenaGrowPlaceModel.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowMarks
  AguaLArenaGrowHash AguaLArenaGrowUpModel AguaLArenaGrowPlaceModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowSweepModel.
Definition sweepKey a ob i m := readWord m a (add (add ob (mul i (W 2))) (W 1)).
Definition sweepHome kind a n2 ob i m := home (growthHash kind (sweepKey a ob i m)) n2.
Definition sweepTarget kind a n2 ob bt i m :=
  let j:=sweepHome kind a n2 ob i m in
  if U i<?U j then upProbe m a ob n2 bt j else j.
Definition sweepTest kind a n2 ob bt i m :=
  if U i<?U (sweepHome kind a n2 ob i m) then
    upRead m a ob (sweepTarget kind a n2 ob bt i m) else upRead m a ob i.
Definition sweepSlot kind a n2 n ob bt i ranges m :=
  let v:=upRead m a ob i in
  if U bt<?U v then
    placement a n ob bt i (sweepTarget kind a n2 ob bt i m) (sweepTest kind a n2 ob bt i m)
      v (sweepKey a ob i m) ranges m else (m,ranges).
Fixpoint sweepFuel fuel kind a n2 n ob bt h ranges m := match fuel with
| O=>(m,ranges)
| Datatypes.S k=>let i:=sub h (W 1) in let next:=sweepSlot kind a n2 n ob bt i ranges m in
    sweepFuel k kind a n2 n ob bt i (snd next) (fst next) end.
Definition sweep kind a n2 n ob bt h ranges m := sweepFuel (Z.to_nat (U h)) kind a n2 n ob bt h ranges m.
End AguaLArenaGrowSweepModel.
