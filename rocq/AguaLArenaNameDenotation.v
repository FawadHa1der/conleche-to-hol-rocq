(** Executable finite readback of the name graph. Recursion is defined here,
    rather than supplied as an interpretation or assumed total on cycles. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaNameGraph.
Import X64Words AguaLArenaNameGraph.
Unset Implicit Arguments.
Module AguaLArenaNameDenotation.
Inductive nameTree :=
| NameAnon | NameStr (parent:nameTree) (component:list nat) | NameNum (parent:nameTree) (number:nat).
Fixpoint denoteName graph fuel h : option nameTree := match fuel with
| O=>None
| Datatypes.S rest=>match nameView graph h with
  | None=>None
  | Some NodeAnon=>Some NameAnon
  | Some (NodeStr p s)=>option_map (fun parent=>NameStr parent s) (denoteName graph rest p)
  | Some (NodeNum p n)=>option_map (fun parent=>NameNum parent (Z.to_nat (U n))) (denoteName graph rest p)
  end
end.
Inductive NameDenotes graph : word->nameTree->Prop :=
| denotes_anon h : nameView graph h=Some NodeAnon -> NameDenotes graph h NameAnon
| denotes_str h p s parent : nameView graph h=Some (NodeStr p s) ->
    NameDenotes graph p parent -> NameDenotes graph h (NameStr parent s)
| denotes_num h p n parent : nameView graph h=Some (NodeNum p n) ->
    NameDenotes graph p parent -> NameDenotes graph h (NameNum parent (Z.to_nat (U n))).
End AguaLArenaNameDenotation.
