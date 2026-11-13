(** The three two-tier name tables, with concrete handle decoding. String
    components are complete byte lists; numeric payloads retain their word.
    Physical pool/record correspondence is a separate proved interface. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable.
Import X64Words AguaLArenaHandle AguaLArenaTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameGraph.
Inductive nameNode :=
| NodeAnon | NodeStr (parent:word) (component:list nat) | NodeNum (parent number:word).
Record nameTables := NameTables {
  anonRows : table unit (handle NameKind) word;
  strRows : table (word*list nat) (handle NameKind) word;
  numRows : table (word*word) (handle NameKind) word
}.
Record nameGraph := NameGraph {
  persistentNames : nameTables;
  scratchNames : nameTables;
  nameScratchOpen : bool
}.
Definition nameRowsAt graph t := if t =? 0 then persistentNames graph else scratchNames graph.
Definition nameNodeAt rows g i : option nameNode :=
  if g =? 0 then option_map (fun _=>NodeAnon) (nth_error (nodes (anonRows rows)) i)
  else if g =? 1 then option_map (fun ps=>NodeStr (fst ps) (snd ps)) (nth_error (nodes (strRows rows)) i)
  else if g =? 2 then option_map (fun pn=>NodeNum (fst pn) (snd pn)) (nth_error (nodes (numRows rows)) i)
  else None.
Definition nameView graph h : option nameNode :=
  if U h <? hmodulus then
    let d:=@decode NameKind h in
    if negb (isWide d) && ((tier d =? 0) || nameScratchOpen graph) then
      nameNodeAt (nameRowsAt graph (tier d)) (tag d) (Z.to_nat (index d))
    else None
  else None.
Definition emptyNameTables := NameTables
  (empty unit (handle NameKind) word) (empty (word*list nat) (handle NameKind) word)
  (empty (word*word) (handle NameKind) word).
Definition emptyNameGraph := NameGraph emptyNameTables emptyNameTables false.
End AguaLArenaNameGraph.
