(** Only actual additions need a payload proof. A hit adds no rows.
    A miss can add just the interner's two arguments as offset and
    length, on the branch selected by the scratch flag. Adapted from
    AguaLPendingHighIntern. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListPhysical
  AguaLArenaUniverseListInternCode AguaLReadOnlyCalls AguaLPendingTempHandles
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingPinRecord AguaLPendingPinResidual
  AguaLPendingWorkerScratchRecord AguaLPendingWorkerScratchWrites
  AguaLPendingPinFootprint AguaLPendingSliceIntern AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaPool
  AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLArenaUniverseListInternCode
  AguaLReadOnlyCalls AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListFresh.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U.

Definition rows m u := U (count (constructorSchema CLevels) m u).
Definition Fresh m t := forall u i, U u < 2 -> rows m u <= U i < rows t u ->
  Forall Low (universeListRecord t u i).
Definition Payload m o n := Forall Low (poolWords m o n).
Lemma same m : Fresh m m.
Proof. intros u i Small New. lia. Qed.
Lemma words_same m t o n : (forall u, words t (tierA 0 u) = words m (tierA 0 u)) ->
  poolWords t o n = poolWords m o n.
Proof.
  intro Pool. unfold poolWords. assert (All : forall len i, poolWordsFrom len t o i = poolWordsFrom len m o i).
  2: { apply All. }
  induction len as [|j IH]; intros i;[reflexivity|].
  cbn [poolWordsFrom]. rewrite IH. unfold poolRead,readWord. rewrite Pool. reflexivity.
Qed.
Lemma append m t u i o n :
  (rows t u = rows m u \/ rows t u = rows m u + 1) ->
  field (constructorSchema CLevels) t u (count (constructorSchema CLevels) m u) (W 0) = o ->
  field (constructorSchema CLevels) t u (count (constructorSchema CLevels) m u) (W 1) = n ->
  (forall a, words t (tierA 0 a) = words m (tierA 0 a)) ->
  Payload m o n -> rows m u <= U i < rows t u -> Forall Low (universeListRecord t u i).
Proof.
  intros Change Base Len Pool Narrow New.
  assert (Eq : i = count (constructorSchema CLevels) m u).
  { apply U_injective. change (U i = rows m u). lia. }
  subst i. unfold universeListRecord. rewrite Base,Len,(words_same _ _ _ _ Pool).
  exact Narrow.
Qed.

Local Opaque exec invoke ld64 X64Words.eqb.
Lemma push k u o n h j s vs t :
  U u < 2 -> invoke P (exec P k) "ls_push" [u;o;n;h;j] s = Ok (vs,t) ->
  Payload (heap s) o n -> Fresh (heap s) (heap t).
Proof.
  intros Small Run Narrow a i Tier New.
  pose proof (AguaLPendingPinFootprint.arrays _ _ _
    (AguaLPendingPinPushes.frame CLevels _ _ _ _ _ Run)) as Pool.
  destruct (tier_small_cases _ Small) as [->| ->].
  - destruct (AguaLPendingPinWrites.actual CLevels k [o;n;h;j] s vs t
      (AguaLPendingPinResidual.writes CLevels (or_intror eq_refl)) Run)
      as [Change _ Written Other _].
    destruct (tier_small_cases _ Tier) as [->| ->].
    + exact (append (heap s) (heap t) (W 0) i o n Change (Written (W 0) eq_refl)
        (Written (W 1) eq_refl) Pool Narrow New).
    + unfold rows in New. rewrite Other in New. lia.
  - destruct (AguaLPendingWorkerScratchRecord.actual CLevels k [o;n;h;j] s vs t
      (AguaLPendingWorkerScratchWrites.writes CLevels (or_intror eq_refl)) Run)
      as [Change _ Written Other _].
    destruct (tier_small_cases _ Tier) as [->| ->].
    + unfold rows in New. rewrite Other in New. lia.
    + exact (append (heap s) (heap t) (W 1) i o n Change (Written (W 0) eq_refl)
        (Written (W 1) eq_refl) Pool Narrow New).
Qed.

Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac take_call H answers mid Run :=
  lazymatch type of H with
  | context [invoke ?p ?cont ?name ?args ?st] =>
    destruct (invoke p cont name args st) as [[answers mid]|] eqn:Run;
      [|discriminate H]
  end.
Local Ltac hit H :=
  lazymatch type of H with
  | context [X64Words.eqb ?v (W 0)] =>
    destruct (X64Words.eqb v (W 0));reduce H
  end.
Theorem intern k o n s vs t :
  invoke P (exec P k) "intern_ls" [o;n] s = Ok (vs,t) ->
  Payload (heap s) o n -> Fresh (heap s) (heap t).
Proof.
  intros Run Before.
  pose proof AguaLPendingSliceIntern.internU as Code.
  assert (Read : AguaLPendingSliceIntern.readers "ls_find" = true) by reflexivity.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code Run) as (r & last & Body & _ & End).
  subst t. destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  unfold exactUniverseListIntern,universeListInternBody,universeListInternHash,
    universeListInternTail,universeListScratch,universeListFindCall,universeListHit,
    universeListOpen,universeListPushCall,universeListReturn in Body.
  cbn [body] in Body. reduce Body.
  take_call Body hv hashed Hash. destruct (AguaLPendingSliceIntern.hash _ _ _ _ _ _ Hash) as [Eq Bound].
  subst hashed. reduce Body.
  take_call Body lv low Find. pose proof (read_only_call _ _ _ _ _ _ _ _ AguaLPendingSliceIntern.read_closed Read Find) as Same.
  subst low. reduce Body. hit Body.
  2: { injection Body as _ End. subst last. apply same. }
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [mode|err] eqn:Mode;
    reduce Body; [|discriminate].
  destruct (X64Words.eqb mode (W 0)) eqn:Off; reduce Body.
  - apply X64Words.eqb_spec in Off. subst mode.
    take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
    exact (push k (W 0) o n _ _ _ pv pushed eq_refl Push Before).
  - take_call Body sv high FindS.
    pose proof (read_only_call _ _ _ _ _ _ _ _ AguaLPendingSliceIntern.read_closed Read FindS) as Same.
    subst high. reduce Body. hit Body.
    + take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
      exact (push k (W 1) o n _ _ _ pv pushed eq_refl Push Before).
    + injection Body as _ End. subst last. apply same.
Qed.

End AguaLPendingTempListFresh.
Print Assumptions AguaLPendingTempListFresh.intern.
