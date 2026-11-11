(** Each successful graph row has exactly the metadata read by the literal
    inline source reader, using its real open-tier and counter checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaHandleWords AguaLArenaTable AguaLArenaColumns AguaLArenaLevelGraph
  AguaLArenaHandleTagTable AguaLArenaLevelNarrowObservation AguaLArenaLevelPhysical
  AguaLArenaLevelPhysicalRows AguaLArenaLevelColumnCode.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaTable AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaHandleTagTable
  AguaLArenaLevelNarrowObservation AguaLArenaLevelPhysical AguaLArenaLevelPhysicalRows
  AguaLArenaLevelColumnCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelNodeMetadata.
Local Opaque U W.
Lemma word_from_value g z : U g=z -> g=W z.
Proof. intros E; rewrite <-(W_U g),E; reflexivity. Qed.
Theorem level_node_metadata rows m g t i node d :
  LevelTierObserved rows m t -> U t<2 -> U i<67108864 -> levelTierOpen m t=true ->
  levelNodeAt rows (U g) (Z.to_nat (U i))=Some (node,d) ->
  levelHasParam arenaTagTable m (narrowWord g t i)=d.
Proof.
  intros Obs T I Open View; unfold levelNodeAt in View.
  destruct (U g =? 0) eqn:G0.
  - apply Z.eqb_eq in G0; apply word_from_value in G0; subst g.
    destruct (nth_error (nodes (zeroRows rows)) (Z.to_nat (U i))) as [x|] eqn:Row; [|discriminate].
    inversion View; subst; now apply level_zero_observation.
  - destruct (U g =? 1) eqn:G1.
    + apply Z.eqb_eq in G1; apply word_from_value in G1; subst g.
      destruct (nth_error (nodes (succRows rows)) (Z.to_nat (U i))) as [x|] eqn:Row; [|discriminate].
      inversion View; subst.
      rewrite level_succ_observation by (try assumption; rewrite (succ_count rows m t Obs); eapply row_index_bound; exact Row).
      exact (column_row_read word (handle LevelKind) word (W 0) 55 (fun d=>d) m t (succRows rows) i x
        (succ_column rows m t Obs) Row).
    + destruct (U g =? 2) eqn:G2.
      * apply Z.eqb_eq in G2; apply word_from_value in G2; subst g.
        destruct (nth_error (nodes (maxRows rows)) (Z.to_nat (U i))) as [[a b]|] eqn:Row; [|discriminate].
        inversion View; subst.
        rewrite level_max_observation by (try assumption; rewrite (max_count rows m t Obs); eapply row_index_bound; exact Row).
        exact (column_row_read (word*word) (handle LevelKind) word (W 0) 56 (fun d=>d) m t (maxRows rows) i (a,b)
          (max_column rows m t Obs) Row).
      * destruct (U g =? 3) eqn:G3.
        -- apply Z.eqb_eq in G3; apply word_from_value in G3; subst g.
           destruct (nth_error (nodes (imaxRows rows)) (Z.to_nat (U i))) as [[a b]|] eqn:Row; [|discriminate].
           inversion View; subst.
           rewrite level_imax_observation by (try assumption; rewrite (imax_count rows m t Obs); eapply row_index_bound; exact Row).
           exact (column_row_read (word*word) (handle LevelKind) word (W 0) 57 (fun d=>d) m t (imaxRows rows) i (a,b)
             (imax_column rows m t Obs) Row).
        -- destruct (U g =? 4) eqn:G4; [|discriminate].
           apply Z.eqb_eq in G4; apply word_from_value in G4; subst g.
           destruct (nth_error (nodes (paramRows rows)) (Z.to_nat (U i))) as [x|] eqn:Row; [|discriminate].
           inversion View; subst; apply level_param_observation; try assumption.
           rewrite (param_count rows m t Obs); eapply row_index_bound; exact Row.
Qed.
Print Assumptions level_node_metadata.
End AguaLArenaLevelNodeMetadata.
