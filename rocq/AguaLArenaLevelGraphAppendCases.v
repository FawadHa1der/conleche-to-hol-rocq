(** Successful views after either-tier append are old views or the new
    constructor row; the actual word and scratch guards are retained. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaLevelGraph
  AguaLArenaLevelGraphAppend AguaLArenaLevelNodeAppendCases.
Import X64Words AguaLArenaHandle AguaLArenaLevelGraph
  AguaLArenaLevelGraphAppend AguaLArenaLevelNodeAppendCases.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelGraphAppendCases.
Local Opaque U W.
Theorem level_graph_append_cases graph scratch new dd handle h node d :
  LevelGraphSized graph -> levelView (appendLevelGraph graph scratch new dd handle) h=Some (node,d) ->
  levelView graph h=Some (node,d) \/ node=new /\ d=nodeStoredMetadata new dd.
Proof.
  intros [P S] View; destruct scratch.
  - unfold levelView in View |- *.
    cbn [appendLevelGraph levelScratchOpen] in View.
    destruct (U h <? hmodulus); [|discriminate].
    destruct (negb (isWide (@decode LevelKind h)) &&
      ((tier (@decode LevelKind h) =? 0) || levelScratchOpen graph)); [|discriminate].
    unfold levelRowsAt in View |- *; destruct (tier (@decode LevelKind h) =? 0).
    + left; exact View.
    + exact (level_node_append_cases (scratchLevels graph) new dd handle
        (tag (@decode LevelKind h)) (Z.to_nat (index (@decode LevelKind h))) node d S View).
  - unfold levelView in View |- *.
    cbn [appendLevelGraph levelScratchOpen] in View.
    destruct (U h <? hmodulus); [|discriminate].
    destruct (negb (isWide (@decode LevelKind h)) &&
      ((tier (@decode LevelKind h) =? 0) || levelScratchOpen graph)); [|discriminate].
    unfold levelRowsAt in View |- *; destruct (tier (@decode LevelKind h) =? 0).
    + exact (level_node_append_cases (persistentLevels graph) new dd handle
        (tag (@decode LevelKind h)) (Z.to_nat (index (@decode LevelKind h))) node d P View).
    + left; exact View.
Qed.
Print Assumptions level_graph_append_cases.
End AguaLArenaLevelGraphAppendCases.
