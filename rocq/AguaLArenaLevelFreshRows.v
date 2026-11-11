(** Exact newly appended views for all five level constructors, with the
    index calculated from the old physical/logical row count. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns
  AguaLArenaLevelGraph AguaLArenaPairFind AguaLArenaLevelGraphAppend AguaLArenaLevelRowAppendCases AguaLArenaLevelNodeAppendCases.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaPairFind
  AguaLArenaLevelGraphAppend AguaLArenaLevelRowAppendCases AguaLArenaLevelNodeAppendCases.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelFreshRows.
Definition levelNodeTag node : Z := match node with
  NodeZero=>0 | NodeSucc _=>1 | NodeMax _ _=>2 | NodeIMax _ _=>3 | NodeParam _=>4 end.
Definition levelNodeCount rows node : nat := match node with
  NodeZero=>List.length (nodes (zeroRows rows)) | NodeSucc _=>List.length (nodes (succRows rows)) |
  NodeMax _ _=>List.length (nodes (maxRows rows)) | NodeIMax _ _=>List.length (nodes (imaxRows rows)) |
  NodeParam _=>List.length (nodes (paramRows rows)) end.
Local Opaque U W.
Lemma row_view_fresh A (tb:table A (handle LevelKind) word) wrap project eq key dd h :
  List.length (derived tb)=List.length (nodes tb) ->
  rowView A (push eq tb key dd h) wrap project (List.length (nodes tb))=Some (wrap key,project dd).
Proof.
  intros Size; unfold rowView; cbn [push nodes]; rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag; cbn [nth_error option_map].
  unfold derivedAt; cbn [push derived]; rewrite app_nth2 by lia.
  now rewrite Size,Nat.sub_diag.
Qed.
Theorem level_node_fresh rows node dd h : LevelRowsSized rows ->
  levelNodeAt (pushLevelRows rows node dd h) (levelNodeTag node) (levelNodeCount rows node)=
    Some (node,nodeStoredMetadata node dd).
Proof.
  intros [Z [S [M [I P]]]]; destruct node as [|u|u v|u v|n].
  - change (rowView unit (push (fun _ _=>true) (zeroRows rows) tt dd h)
      (fun _=>NodeZero) (fun _=>W 0) (List.length (nodes (zeroRows rows)))=Some (NodeZero,W 0)).
    exact (row_view_fresh unit (zeroRows rows) (fun _=>NodeZero) (fun _=>W 0) (fun _ _=>true) tt dd h Z).
  - change (rowView word (push eqb (succRows rows) u dd h) NodeSucc (fun d=>d)
      (List.length (nodes (succRows rows)))=Some (NodeSucc u,dd)).
    exact (row_view_fresh word (succRows rows) NodeSucc (fun d=>d) eqb u dd h S).
  - apply (row_view_fresh (word*word) (maxRows rows) (fun uv=>NodeMax (fst uv) (snd uv))
      (fun d=>d) pairEq (u,v) dd h M).
  - apply (row_view_fresh (word*word) (imaxRows rows) (fun uv=>NodeIMax (fst uv) (snd uv))
      (fun d=>d) pairEq (u,v) dd h I).
  - apply (row_view_fresh word (paramRows rows) NodeParam (fun _=>W 1) eqb n dd h P).
Qed.
Print Assumptions level_node_fresh.
End AguaLArenaLevelFreshRows.
