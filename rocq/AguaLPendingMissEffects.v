(** The lookup and both EREC comparison paths require only a property
    at worker entry. No reachability, comparison outcome, successful
    memo write or memo miss is a premise of the table invariant. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaLevelGraph
  AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
  AguaLArenaLevelDenotation AguaLArenaLevelSyntax AguaLArenaNameLevelInvariant
  AguaLArenaNameMemoryExtension AguaLArenaNameMemorySyntax
  AguaLArenaMemoFindFunction AguaLPendingReadbackGrowth AguaLPendingGraphState
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphPath
  AguaLPendingWorkerGraphEffects AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingLqPath AguaLPendingLqSites AguaLPendingPool
  AguaLPendingMissTables AguaLPendingMissScope AguaLPendingMissRoutes AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLArenaPhysicalLevelDenotation AguaLArenaLevelDenotation AguaLArenaLevelSyntax
  AguaLArenaNameLevelInvariant AguaLArenaNameMemoryExtension AguaLArenaNameMemorySyntax
  AguaLArenaMemoFindFunction AguaLPendingReadbackGrowth AguaLPendingGraphState
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphPath
  AguaLPendingWorkerGraphEffects AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingLqPath AguaLPendingPool AguaLPendingMissTables AguaLPendingMissScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMissEffects.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U run exec invoke pinned physicalLevelView.

Definition Tables m := forall x, field m x -> Readable m x.
Lemma grow m t g h x :
  Observed g m -> Observed h t -> Grows g h -> Readable m x -> Readable t x.
Proof.
  intros [Old _] [New _] [Names [Levels _]] (nf & lf & l & Read).
  exists nf,lf,l.
  rewrite (physical_level_syntax_readback _ _ _ (invariant_levels _ _ _ Old)) in Read.
  rewrite (physical_level_syntax_readback _ _ _ (invariant_levels _ _ _ New)).
  unfold denoteSyntaxLevel in Read |- *.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) (lg g) lf x)
    as [tree|] eqn:Tree; [|discriminate].
  assert (Keep : forall z n, denoteMemorySyntaxName m nf z = Some n ->
      denoteMemorySyntaxName t nf z = Some n).
  { intros z n. exact (name_memory_syntax_extend _ _ _ _ nf z n
      (invariant_names _ _ _ Old) (invariant_names _ _ _ New) Names). }
  rewrite (level_tree _ _ _ _ Keep Levels _ _ _ Tree). exact Read.
Qed.

Lemma tables m t g h :
  Observed g m -> Observed h t -> Grows g h ->
  Frame m t -> Tables m -> Tables t.
Proof.
  intros Old New Views Keep Before x (p & Ptr & Load).
  apply (grow _ _ _ _ _ Old New Views). apply Before.
  exists p. split;[exact (transfer _ _ _ Keep Ptr)|].
  unfold ld64 in Load. rewrite (Keep (tier0 136) (or_introl eq_refl)) in Load. exact Load.
Qed.

Definition Expressions root fuel args m base :=
  forall owner k outputs a b s x answers after,
    Reach root fuel args m owner (Datatypes.S k) (Call outputs "lvl_eq_c" [a;b]) s ->
    AguaLPendingLqSites.Site owner a b ->
    (owner = "proof_irrel_half" \/ owner = "quick_sort") ->
    evalArgs [a;b] s = Ok [x;pinned base] ->
    run P k "lvl_eq_c" [x;pinned base] (heap s) = Ok (answers,after) ->
    head_word answers = W 2 ->
    (exists slot steps, memoFindModel schema (heap s) x (pinned base) = [W 0;slot;steps]) ->
    x <> pinned base -> physicalLevelView (heap s) x <> Some NodeZero ->
    Readable (heap s) x.

Theorem misses root fuel args m base g replies t :
  allowed root = true -> ordinary root = true -> route root = None ->
  Observed g m -> Leaves root fuel args m -> run P fuel root args m = Ok (replies,t) ->
  Tables m -> Expressions root fuel args m base ->
  Misses root fuel args m base.
Proof.
  intros Allowed Ordinary Outside Seen Support Run Good Exprs
    owner k outputs a b s x answers after Path Site Args Call Yes Miss Diff Nonzero.
  destruct (location root fuel args m g t Support replies owner k outputs a b s
    Ordinary Run Seen Path) as (y & SeenAt & More & _).
  pose proof (proj2 (AguaLPendingMissRoutes.path _ _ _ _ _ _ _ _ Allowed Outside Path
    [x;pinned base] Args)) as Field.
  pose proof (AguaLPendingMissTables.preserved _ _ _ _ _ _ _ _ Allowed Path) as Keep.
  specialize (Exprs owner k outputs a b s x answers after Path Site).
  destruct Site.
  - exact (grow _ _ _ _ _ Seen SeenAt More (Good x (Field eq_refl Keep))).
  - exact (grow _ _ _ _ _ Seen SeenAt More (Good x (Field eq_refl Keep))).
  - exact (Exprs (or_introl eq_refl) Args Call Yes Miss Diff Nonzero).
  - exact (Exprs (or_intror eq_refl) Args Call Yes Miss Diff Nonzero).
Qed.
End AguaLPendingMissEffects.
