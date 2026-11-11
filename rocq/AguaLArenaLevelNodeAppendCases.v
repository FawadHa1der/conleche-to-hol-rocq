(** Exact view classification for all five logical constructor appends. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns
  AguaLArenaPairFind AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelRowAppendCases.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns
  AguaLArenaPairFind AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelRowAppendCases.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelNodeAppendCases.
Definition nodeStoredMetadata node d := match node with NodeZero=>W 0 | NodeParam _=>W 1 | _=>d end.
Local Opaque U W.
Theorem level_node_append_cases rows new dd h g i node d :
  LevelRowsSized rows -> levelNodeAt (pushLevelRows rows new dd h) g i=Some (node,d) ->
  levelNodeAt rows g i=Some (node,d) \/ node=new /\ d=nodeStoredMetadata new dd.
Proof.
  intros [Z [S [M [I P]]]] View; destruct new as [|u|u v|u v|n];
    unfold levelNodeAt in View |- *;
    cbn [pushLevelRows zeroRows succRows maxRows imaxRows paramRows nodeStoredMetadata] in View |- *;
    repeat match goal with V:context [if ?b then _ else _] |- _ => destruct b end;
    try (left; exact View).
  - exact (row_view_append_cases unit (zeroRows rows) (fun _=>NodeZero) (fun _=>W 0)
      (fun _ _=>true) tt dd h i node d Z View).
  - exact (row_view_append_cases word (succRows rows) NodeSucc (fun d=>d)
      eqb u dd h i node d S View).
  - exact (row_view_append_cases (word*word) (maxRows rows) (fun uv=>NodeMax (fst uv) (snd uv)) (fun d=>d)
      pairEq (u,v) dd h i node d M View).
  - exact (row_view_append_cases (word*word) (imaxRows rows) (fun uv=>NodeIMax (fst uv) (snd uv)) (fun d=>d)
      pairEq (u,v) dd h i node d I View).
  - exact (row_view_append_cases word (paramRows rows) NodeParam (fun _=>W 1)
      eqb n dd h i node d P View).
Qed.
Print Assumptions level_node_append_cases.
End AguaLArenaLevelNodeAppendCases.
