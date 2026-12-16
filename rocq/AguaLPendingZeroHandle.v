(** A successful finite LZero read in a closed arena has a unique wire
    representation. Every live row in the nullary store maps the same
    unit key to its own handle, including row zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportC X64Words AguaL AguaLArenaMemory
  AguaLArenaHandle AguaLArenaHandleWords AguaLArenaHandleNarrowEta
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable
  AguaLArenaRelation AguaLArenaNullaryAppend AguaLArenaNameMemorySyntax
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelFreshRows
  AguaLArenaLevelNodeRows AguaLArenaLevelPhysicalNodes AguaLArenaLevelSyntax
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLFrontLevelMeaning AguaLFrontLevelTable AguaLFrontDecodedIds
  AguaLFrontAllFileRecord AguaLFrontUtf8State AguaLFrontPreludePrefix.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaHandleWords AguaLArenaHandleNarrowEta AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaNullaryAppend AguaLArenaNameMemorySyntax AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelFreshRows AguaLArenaLevelNodeRows
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelSyntax AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLFrontLevelMeaning AguaLFrontLevelTable
  AguaLFrontDecodedIds AguaLFrontAllFileRecord AguaLFrontUtf8State
  AguaLFrontPreludePrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingZeroHandle.

Local Opaque U W denoteLevel ExportC.applyLine.

Lemma zero_view levels m h :
  FrontLevelMeaning levels m h Syntax.LZero ->
  exists d, levelView levels h = Some (NodeZero,d).
Proof.
  intros (nf & lf & Read). unfold denoteSyntaxLevel in Read.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) levels lf h)
    as [tree|] eqn:Eval; [|discriminate].
  destruct tree; try discriminate.
  pose proof (denote_level_sound _ _ _ _ _ _ Eval) as Meaning.
  inversion Meaning; subst. eexists. eassumption.
Qed.

Lemma closed_handle levels m h d :
  LevelStores levels m -> readWord m (tier0 1) (W 1) = W 0 ->
  levelView levels h = Some (NodeZero,d) -> h = W 0.
Proof.
  intros Stores Flag View.
  destruct (proj1 Stores) as [_ [Closed [Persistent _]]].
  rewrite Flag, X64Words.eqb_refl in Closed.
  change (false = levelScratchOpen levels) in Closed.
  unfold levelView in View.
  destruct (U h <? hmodulus) eqn:Fit; [apply Z.ltb_lt in Fit|discriminate].
  destruct (negb (isWide (@decode LevelKind h)) &&
    ((tier (@decode LevelKind h) =? 0) || levelScratchOpen levels)) eqn:Open;
    [|discriminate].
  rewrite <- Closed, Bool.orb_false_r in Open.
  apply Bool.andb_true_iff in Open as [Shape Tier].
  apply Bool.negb_true_iff in Shape. apply Z.eqb_eq in Tier.
  pose proof (narrow_word_eta LevelKind h Fit Shape) as Eta.
  destruct (narrow_field_bounds LevelKind (decode h) Shape) as [_ [_ Bound]].
  assert (IW : U (W (index (@decode LevelKind h))) = index (@decode LevelKind h)).
  { rewrite U_W,Z.mod_small; [reflexivity|unfold wordModulus; lia]. }
  rewrite Tier in View, Eta.
  assert (Tag : tag (@decode LevelKind h) = 0).
  { change (tag (@decode LevelKind h) = levelNodeTag NodeZero).
    refine (proj1 (level_node_stored_fields levels m (W 0)
      (W (index (@decode LevelKind h))) (tag (@decode LevelKind h)) NodeZero d
      Stores _ _)).
    - rewrite zero_unsigned. lia.
    - rewrite zero_unsigned,IW. exact View. }
  rewrite Tag in Eta, View.
  change (option_map (fun _ : unit => (NodeZero,W 0))
    (nth_error (nodes (zeroRows (persistentLevels levels)))
      (Z.to_nat (index (@decode LevelKind h)))) = Some (NodeZero,d)) in View.
  destruct (nth_error (nodes (zeroRows (persistentLevels levels)))
    (Z.to_nat (index (@decode LevelKind h)))) as [[]|] eqn:Row; [|discriminate].
  assert (First : nth_error (nodes (zeroRows (persistentLevels levels))) 0%nat = Some tt).
  { revert Row. destruct (nodes (zeroRows (persistentLevels levels))) as [|[] rest].
    - intro Impossible. rewrite nth_error_nil in Impossible. discriminate.
    - intro Any. reflexivity. }
  destruct Persistent as [_ [_ [_ [_ [Forward _]]]]].
  pose proof (Forward (W (index (@decode LevelKind h))) tt
    ltac:(rewrite IW; exact Row)) as Here.
  pose proof (Forward (W 0) tt ltac:(rewrite zero_unsigned; exact First)) as Start.
  change (find (fun (_ _ : unit) => true) (zeroRows (persistentLevels levels)) tt =
    Some (decode (narrowWord (W 0) (W 0) (W (index (@decode LevelKind h)))))) in Here.
  rewrite Eta in Here.
  assert (Zero : makeHandle (constructorSchema CZero) (W 0) (W 0) = W 0).
  { change (narrowWord (W 0) (W 0) (W 0) = W 0).
    apply U_injective. rewrite narrow_word_value by (rewrite zero_unsigned; lia).
    rewrite zero_unsigned. reflexivity. }
  rewrite Zero, Here in Start.
  apply (decode_injective LevelKind h (W 0)); [exact Fit| |congruence].
  rewrite zero_unsigned. unfold hmodulus. lia.
Qed.

Lemma canonical levels m h :
  LevelStores levels m -> readWord m (tier0 1) (W 1) = W 0 ->
  FrontLevelMeaning levels m h Syntax.LZero ->
  h = W 0 /\ physicalLevelView m h = Some NodeZero.
Proof.
  intros Stores Flag Meaning.
  destruct (zero_view _ _ _ Meaning) as [d View].
  split; [exact (closed_handle levels m h d Stores Flag View)|].
  rewrite (physical_level_view_stores _ _ _ Stores), View. reflexivity.
Qed.

Lemma lines_keep_zero records st user :
  table_get (st_levels st) 0%nat = Some Syntax.LZero ->
  applyAllFileLines st records = inr user ->
  table_get (st_levels user) 0%nat = Some Syntax.LZero.
Proof.
  revert st. induction records as [|r rest IH]; intros st Zero Fold.
  - cbn [applyAllFileLines] in Fold. injection Fold as Same. subst user. exact Zero.
  - cbn [applyAllFileLines] in Fold.
    destruct (ExportC.applyLine st (allFileScanLine r)) as [err|next] eqn:Step;
      [discriminate|].
    destruct (@ExportC.applyLine_extends _ _ _ Step) as [_ [Levels _]].
    exact (IH next (Levels _ _ Zero) Fold).
Qed.

Theorem table_zero records user raw prefix levels m handles :
  applyAllFileLines StateD_init records = inr user ->
  Utf8State raw (prependDeclarations prefix user) ->
  FrontLevelTable levels m handles (st_levels raw) ->
  readWord m (tier0 1) (W 1) = W 0 ->
  physicalLevelView m (W 0) = Some NodeZero.
Proof.
  intros Fold Utf8 (Stores & _ & Table) Flag.
  assert (Read : table_get (st_levels raw) 0%nat = Some Syntax.LZero).
  { rewrite (utf8_levels _ _ Utf8).
    exact (lines_keep_zero records StateD_init user eq_refl Fold). }
  destruct (decoded_ids_get_inverse _ _ _ _ Table _ _ Read) as (h & _ & Meaning).
  destruct (canonical _ _ _ Stores Flag Meaning) as [Same View].
  rewrite Same in View. exact View.
Qed.

End AguaLPendingZeroHandle.
Print Assumptions AguaLPendingZeroHandle.canonical AguaLPendingZeroHandle.table_zero.
