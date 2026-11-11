(** Finite marked-entry displacement chain kinnerW. Both the entry budget
    and wrapped-probe abort are explicit; no successful result is presumed. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowHash AguaLArenaGrowSweepModel
  AguaLArenaReinsertProbeModel AguaLArenaReinsertPlaceModel.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowHash AguaLArenaGrowSweepModel
  AguaLArenaReinsertProbeModel AguaLArenaReinsertPlaceModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertInnerModel.
Definition innerProbe kind a n ob bt i m := reinsertProbe m a ob n i bt (sweepHome kind a n ob i m) (W 0).
Definition innerPlace a ob i j v m := reinsertPlacement a ob i j (sub v (W 9223372036854775808)) (sweepKey a ob i m) m.
Fixpoint innerFuel fuel kind a n ob bt i e v m :=
  if halfModulus<=?U v then
    match fuel with O=>None | Datatypes.S k=>
      if eqb e (W 0) then None else
      match innerProbe kind a n ob bt i m with
      | None=>None | Some j=>let placed:=innerPlace a ob i j v m in
        innerFuel k kind a n ob bt i (sub e (W 1)) (snd placed) (fst placed) end end
  else Some (m,e).
Definition innerChain kind a n ob bt i e v m := innerFuel (Z.to_nat (U e)) kind a n ob bt i e v m.
End AguaLArenaReinsertInnerModel.
