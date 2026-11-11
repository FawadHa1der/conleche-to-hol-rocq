(** A finite level graph built from the five existing two-tier table models.
    Handles are decoded by the proved con-ron representation. Wide handles,
    non-32-bit words, closed scratch tiers and absent rows are rejected. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelGraph.
Inductive levelNode :=
| NodeZero | NodeSucc (child:word) | NodeMax (left right:word)
| NodeIMax (left right:word) | NodeParam (name:word).
Record levelTables := LevelTables {
  zeroRows : table unit (handle LevelKind) word;
  succRows : table word (handle LevelKind) word;
  maxRows : table (word*word) (handle LevelKind) word;
  imaxRows : table (word*word) (handle LevelKind) word;
  paramRows : table word (handle LevelKind) word
}.
Record levelGraph := LevelGraph {
  persistentLevels : levelTables;
  scratchLevels : levelTables;
  levelScratchOpen : bool
}.
Definition levelRowsAt graph t := if t =? 0 then persistentLevels graph else scratchLevels graph.
Definition levelNodeAt rows g i : option (levelNode*word) :=
  if g =? 0 then option_map (fun _=> (NodeZero,W 0)) (nth_error (nodes (zeroRows rows)) i)
  else if g =? 1 then option_map (fun u=>(NodeSucc u,
    derivedAt word (handle LevelKind) word (W 0) (succRows rows) i)) (nth_error (nodes (succRows rows)) i)
  else if g =? 2 then option_map (fun uv=>(NodeMax (fst uv) (snd uv),
    derivedAt (word*word) (handle LevelKind) word (W 0) (maxRows rows) i)) (nth_error (nodes (maxRows rows)) i)
  else if g =? 3 then option_map (fun uv=>(NodeIMax (fst uv) (snd uv),
    derivedAt (word*word) (handle LevelKind) word (W 0) (imaxRows rows) i)) (nth_error (nodes (imaxRows rows)) i)
  else if g =? 4 then option_map (fun n=>(NodeParam n,W 1)) (nth_error (nodes (paramRows rows)) i)
  else None.
Definition levelView graph h : option (levelNode*word) :=
  if U h <? hmodulus then
    let d:=@decode LevelKind h in
    if negb (isWide d) && ((tier d =? 0) || levelScratchOpen graph) then
      levelNodeAt (levelRowsAt graph (tier d)) (tag d) (Z.to_nat (index d))
    else None
  else None.
Definition graphHasParam graph h := match levelView graph h with
  | Some (_,d)=>d | None=>W 0 end.
Definition emptyLevelTables := LevelTables
  (empty unit (handle LevelKind) word) (empty word (handle LevelKind) word)
  (empty (word*word) (handle LevelKind) word) (empty (word*word) (handle LevelKind) word)
  (empty word (handle LevelKind) word).
Definition emptyLevelGraph := LevelGraph emptyLevelTables emptyLevelTables false.
End AguaLArenaLevelGraph.
