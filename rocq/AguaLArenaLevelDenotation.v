(** Executable, fuel-bounded denotation of the finite level graph. The name
    decoder is the separate name-graph interface; level recursion itself is
    defined here and cannot be supplied as an assumed interpretation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaLevelGraph.
Import X64Words AguaLArenaLevelGraph.
Unset Implicit Arguments.
Module AguaLArenaLevelDenotation.
Inductive levelTree (N:Type) :=
| TreeZero | TreeSucc (child:levelTree N)
| TreeMax (left right:levelTree N) | TreeIMax (left right:levelTree N)
| TreeParam (name:N).
Arguments TreeZero {N}.
Arguments TreeSucc {N} _.
Arguments TreeMax {N} _ _.
Arguments TreeIMax {N} _ _.
Arguments TreeParam {N} _.
Fixpoint denoteLevel N (names:word->option N) graph fuel h : option (levelTree N) :=
  match fuel with
  | O=>None
  | Datatypes.S rest=>match levelView graph h with
    | None=>None
    | Some (NodeZero,_)=>Some TreeZero
    | Some (NodeSucc u,_)=>option_map TreeSucc (denoteLevel N names graph rest u)
    | Some (NodeMax u v,_)=>match denoteLevel N names graph rest u,denoteLevel N names graph rest v with
       | Some a,Some b=>Some (TreeMax a b) | _,_=>None end
    | Some (NodeIMax u v,_)=>match denoteLevel N names graph rest u,denoteLevel N names graph rest v with
       | Some a,Some b=>Some (TreeIMax a b) | _,_=>None end
    | Some (NodeParam n,_)=>option_map TreeParam (names n)
    end
  end.
Inductive LevelDenotes N (names:word->option N) graph : word->levelTree N->Prop :=
| denotes_zero h d : levelView graph h=Some (NodeZero,d) ->
    LevelDenotes N names graph h TreeZero
| denotes_succ h d u a : levelView graph h=Some (NodeSucc u,d) ->
    LevelDenotes N names graph u a -> LevelDenotes N names graph h (TreeSucc a)
| denotes_max h d u v a b : levelView graph h=Some (NodeMax u v,d) ->
    LevelDenotes N names graph u a -> LevelDenotes N names graph v b ->
    LevelDenotes N names graph h (TreeMax a b)
| denotes_imax h d u v a b : levelView graph h=Some (NodeIMax u v,d) ->
    LevelDenotes N names graph u a -> LevelDenotes N names graph v b ->
    LevelDenotes N names graph h (TreeIMax a b)
| denotes_param h d n a : levelView graph h=Some (NodeParam n,d) -> names n=Some a ->
    LevelDenotes N names graph h (TreeParam a).
Fixpoint treeHasParam N (t:levelTree N) : bool := match t with
| TreeZero=>false | TreeSucc a=>treeHasParam N a
| TreeMax a b | TreeIMax a b=>treeHasParam N a || treeHasParam N b
| TreeParam _=>true end.
End AguaLArenaLevelDenotation.
