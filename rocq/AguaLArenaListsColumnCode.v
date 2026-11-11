(** Exact level-list metadata reader used by const_push. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelColumnCode.
Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelColumnCode.
Unset Implicit Arguments.
Module AguaLArenaListsColumnCode.
Definition listsColumnTail := Ite levelColumnOpen
  (Ite (Compare Eq (Var 6) (Const (W 0))) (levelColumnBranch (W 40) 58) Skip) Skip.
Definition listsColumnRead table := levelColumnHead table listsColumnTail.
Definition listsHasParam table m u :=
  let t:=handleTierWord u in let g:=handleTagWord table u in let i:=handleIndexWord u in
  if eqb t (W 0) || negb (eqb (readWord m (tier0 1) (W 1)) (W 0)) then
    if eqb g (W 0) then levelColumnAt m t i (W 40) 58 else W 0
  else W 0.
End AguaLArenaListsColumnCode.
