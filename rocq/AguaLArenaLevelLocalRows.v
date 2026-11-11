(** Three finite-row annotation laws imply all local metadata equations.
    These laws mention only stored rows, stored columns and one-hop graph
    observations, so they can be maintained by the actual append routines. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandle AguaLArenaTable
  AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaLevelMetadataEquations.
Import X64Words X64CompilerBin AguaLArenaHandle AguaLArenaTable
  AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaLevelMetadataEquations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelLocalRows.
Record LocalLevelRows graph rows : Prop := {
  succ_local : forall i u,nth_error (nodes (succRows rows)) i=Some u ->
    derivedAt word (handle LevelKind) word (W 0) (succRows rows) i=graphHasParam graph u;
  max_local : forall i u v,nth_error (nodes (maxRows rows)) i=Some (u,v) ->
    derivedAt (word*word) (handle LevelKind) word (W 0) (maxRows rows) i=
      evalBin BOr (graphHasParam graph u) (graphHasParam graph v);
  imax_local : forall i u v,nth_error (nodes (imaxRows rows)) i=Some (u,v) ->
    derivedAt (word*word) (handle LevelKind) word (W 0) (imaxRows rows) i=
      evalBin BOr (graphHasParam graph u) (graphHasParam graph v)
}.
Theorem local_node_equation graph rows g i node d : LocalLevelRows graph rows ->
  levelNodeAt rows g i=Some (node,d) -> d=nodeMetadata graph node.
Proof.
  intros Local View; unfold levelNodeAt in View; destruct (g =? 0).
  - destruct (nth_error (nodes (zeroRows rows)) i); inversion View; reflexivity.
  - destruct (g =? 1).
    + destruct (nth_error (nodes (succRows rows)) i) as [u|] eqn:Row; [|discriminate].
      inversion View; subst; apply (succ_local graph rows Local); exact Row.
    + destruct (g =? 2).
      * destruct (nth_error (nodes (maxRows rows)) i) as [[u v]|] eqn:Row; [|discriminate].
        inversion View; subst; apply (max_local graph rows Local); exact Row.
      * destruct (g =? 3).
        -- destruct (nth_error (nodes (imaxRows rows)) i) as [[u v]|] eqn:Row; [|discriminate].
           inversion View; subst; apply (imax_local graph rows Local); exact Row.
        -- destruct (g =? 4); [|discriminate].
           destruct (nth_error (nodes (paramRows rows)) i); inversion View; reflexivity.
Qed.
Local Opaque U W.
Theorem local_rows_metadata graph :
  LocalLevelRows graph (persistentLevels graph) -> LocalLevelRows graph (scratchLevels graph) ->
  MetadataEquations graph.
Proof.
  intros P S h node d View; unfold levelView in View.
  destruct (U h <? hmodulus); [|discriminate].
  destruct (negb (isWide (@decode LevelKind h)) &&
    ((tier (@decode LevelKind h) =? 0) || levelScratchOpen graph)); [|discriminate].
  unfold levelRowsAt in View; destruct (tier (@decode LevelKind h) =? 0).
  - eapply (local_node_equation graph (persistentLevels graph)); eassumption.
  - eapply (local_node_equation graph (scratchLevels graph)); eassumption.
Qed.
Theorem local_rows_empty graph : LocalLevelRows graph emptyLevelTables.
Proof.
  constructor; intros; cbn [emptyLevelTables succRows maxRows imaxRows empty nodes] in *;
    rewrite nth_error_nil in *; discriminate.
Qed.
Print Assumptions local_rows_metadata.
End AguaLArenaLevelLocalRows.
