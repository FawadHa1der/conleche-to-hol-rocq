(** Recover all four graph observations after the exact flag bracket.
    At no point is LevelGraphInvariant assumed of a level graph with
    its scratch rows hidden. All non-name observations pass from the
    original state directly to the restored state. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaExtraConstructorFrame
  AguaLArenaStoreReflag AguaLArenaNameReflag AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameGraphExtension AguaLArenaNameStores AguaLArenaNameLevelInvariant
  AguaLFrontIdGet AguaLPendingGraphState AguaLPendingGraphPromote
  AguaLPendingPinPushes AguaLPendingPromoteNames AguaLPendingPinUnchanged
  AguaLArenaNameAnonPromotionBracket AguaLArenaNameNumberPromotionBracket
  AguaCheckerSourcePart040 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaExtraConstructorFrame
  AguaLArenaStoreReflag AguaLArenaNameReflag AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameGraphExtension AguaLArenaNameStores AguaLArenaNameLevelInvariant
  AguaLFrontIdGet AguaLPendingGraphState AguaLPendingGraphPromote
  AguaLPendingPinPushes AguaLPendingPromoteNames
  AguaLArenaNameAnonPromotionBracket AguaLArenaNameNumberPromotionBracket.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteBracket.
Local Notation P := AguaCheckerSourceProgram.
Module Uc := AguaLPendingPinUnchanged.

Lemma anon_code : lookup P "pi_nanon" = Some AguaCheckerSourceFn1280.
Proof. reflexivity. Qed.
Lemma number_code : lookup P "pi_nnum" = Some AguaCheckerSourceFn1281.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add set64.

Lemma bracket_frame c m t saved :
  readWord m (tier0 1) (W 1) = saved ->
  bound (W 1) (words t (tier0 1)) = true ->
  Footprint c (reflagMemory m (W 0)) t ->
  Footprint c m (reflagMemory t saved).
Proof.
  intros Old Room [Arrays Controls Size]. constructor.
  - intros a X R S Other. rewrite reflag_words_other by exact Other.
    rewrite (Arrays a X R S Other). apply reflag_words_other. exact Other.
  - intros i A B. destruct (X64Words.eqb i (W 1)) eqn:E.
    + apply X64Words.eqb_spec in E. subst i. rewrite (reflag_flag_read t saved Room).
      symmetry. exact Old.
    + apply X64Words.eqb_false in E. rewrite reflag_control_other by exact E.
      rewrite (Controls i A B). apply reflag_control_other. exact E.
  - rewrite reflag_size,Size,reflag_size. reflexivity.
Qed.

Theorem bracket x c k args m s values t saved :
  ld64 m (tier0 1) (W 1) = Ok saved ->
  heap s = reflagMemory m (W 0) ->
  invoke P (exec P k) (main c) args s = Ok (values,t) ->
  bound (W 1) (words (heap t) (tier0 1)) = true ->
  Opened x m -> Opened x (reflagMemory (heap t) saved).
Proof.
  intros Load Start Run Room (y & [[Names Levels Inv] [Lists Expr]] & Children & Grow).
  pose proof (front_id_ld64 _ _ _ _ Load) as Old.
  pose proof (AguaLPendingPromoteNames.frame c k args s values t Run) as Writes.
  rewrite Start in Writes.
  pose proof (bracket_frame _ _ _ _ Old Room Writes) as Frame.
  set (g := nameGraphReflag (ng y) false).
  assert (Seen : NameStores g (heap s)).
  { rewrite Start. pose proof (name_stores_reflag _ _ (W 0) Names) as Seen.
    rewrite X64Words.eqb_refl in Seen. exact Seen. }
  destruct (during c k args s values t g Seen eq_refl Run)
    as (h & After & Off & _ & Low & High).
  pose proof (name_stores_reflag _ _ saved After) as New.
  set (z := nameGraphReflag h (negb (X64Words.eqb saved (W 0)))) in *.
  assert (Extend : NameViewsExtend (ng y) z).
  { apply name_graph_views_extend. split.
    - pose proof (proj1 (proj1 Names)) as Mode. rewrite Old in Mode. exact Mode.
    - exact (conj Low High). }
  assert (K : constructorKind (nameTag c) = NameKind) by (destruct c; reflexivity).
  exists (Graphs z (lg y) (ul y) (eg y)). split.
  - split.
    + constructor.
      * exact New.
      * exact (Uc.levels _ _ _ Frame _ ltac:(rewrite K; discriminate) Levels).
      * exact Inv.
    + split.
      * exact (Uc.lists _ _ _ Frame _ ltac:(rewrite K; discriminate) Lists).
      * exact (Uc.expressions _ _ _ Frame _ ltac:(rewrite K; discriminate) Expr).
  - split; [exact Children|].
    destruct Grow as [Before Rest]. split; [|exact Rest].
    intros a b Read. exact (Extend _ _ (Before _ _ Read)).
Qed.

Theorem anonymous x k s replies t :
  invoke P (exec P k) "pi_nanon" [] s = Ok (replies,t) ->
  Opened x (heap s) -> Opened x (heap t).
Proof.
  intro Run.
  destruct (pi_nanon_literal_success _ _ _ _ _ anon_code Run)
    as (_ & n & saved & vs & after & _ & [Load _ Call Room] & _ & Last).
  rewrite Last. exact (bracket x Anonymous n [] (heap s)
    (piNAnonCleared (State (heap s) (localsInit [])) saved) vs after saved
    Load eq_refl Call Room).
Qed.

Theorem numeric x k a b s replies t :
  invoke P (exec P k) "pi_nnum" [a;b] s = Ok (replies,t) ->
  Opened x (heap s) -> Opened x (heap t).
Proof.
  intro Run.
  destruct (pi_nnum_literal_success _ _ _ _ _ _ _ number_code Run)
    as (_ & n & saved & vs & after & _ & [Load _ Call Room] & _ & Last).
  rewrite Last. exact (bracket x Numeric n [a;b] (heap s)
    (piNNumCleared (State (heap s) (localsInit [a;b])) saved) vs after saved
    Load eq_refl Call Room).
Qed.
End AguaLPendingPromoteBracket.
