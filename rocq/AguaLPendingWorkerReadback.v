(** Recover the two observational graphs directly from both physical
    tiers. Only literal records use a partial discriminator. These
    tables witness row observation and make no hash-index claims. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFields
  AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
  AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLArenaUniverseListReadback
  AguaLAbiValueIndices.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFields
  AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
  AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLArenaUniverseListReadback.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerReadback.

Local Opaque W U physicalExprLiteral.

Definition rows (A : Type) (k : kind) (n : word) (read : word -> A)
    : table A (handle k) word :=
  Table (map (fun i => read (W (Z.of_nat i))) (seq 0 (Z.to_nat (U n)))) [] [].

Lemma size A k n read : U n = Z.of_nat (List.length (nodes (rows A k n read))).
Proof.
  cbn [rows nodes]. rewrite length_map,length_seq,Z2Nat.id; [reflexivity|exact (proj1 (U_range n))].
Qed.
Lemma at_index A k n read i value :
  nth_error (nodes (rows A k n read)) (Z.to_nat (U i)) = Some value ->
  U i < U n /\ read i = value.
Proof.
  intro At.
  assert (Within : (Z.to_nat (U i) < List.length (nodes (rows A k n read)))%nat)
    by (apply nth_error_Some;rewrite At;discriminate).
  cbn [rows nodes] in Within,At. rewrite length_map,length_seq in Within.
  rewrite (@AguaLAbiValueIndices.mapped_seq_at _ _ _ _ Within) in At.
  change (Some (read (W (Z.of_nat (Z.to_nat (U i))))) = Some value) in At.
  rewrite Z2Nat.id,W_U in At by exact (proj1 (U_range i)).
  split; [pose proof (U_range i); pose proof (U_range n); lia|now injection At].
Qed.

Definition lists m u := rows _ LevelsKind (count (constructorSchema CLevels) m u)
  (universeListRecord m u).
Lemma list_tier m u : UniverseListTierObserved (lists m u) m u.
Proof.
  constructor; [apply size|]. intros i key At.
  exact (proj2 (at_index _ _ _ _ _ _ At)).
Qed.
Definition openFlag m := negb (X64Words.eqb (readWord m (tier0 1) (W 1)) (W 0)).
Definition list_graph m := UniverseListGraph (lists m (W 0)) (lists m (W 1)) (openFlag m).
Theorem list_state m : UniverseListsObserved (list_graph m) m.
Proof. exact (conj eq_refl (conj (list_tier _ _) (list_tier _ _))). Qed.

Definition ValidAt m u := forall i, U i < U (count (constructorSchema CLit) m u) ->
  exists value, physicalExprLiteral m u i = Some value.
Definition Valid m := ValidAt m (W 0) /\ ValidAt m (W 1).
Lemma from_expr x m : ExprObserved x m -> Valid m.
Proof.
  intros [_ [Low High]].
  assert (One : forall r u, ExprTierObserved r m u -> ValidAt m u).
  { intros r u Obs i Small. destruct (expr_lits _ _ _ Obs) as [Count Read].
    assert (Bound : (Z.to_nat (U i) < List.length (nodes (litRows r)))%nat)
      by (pose proof (U_range i); lia).
    apply nth_error_Some in Bound.
    destruct (nth_error (nodes (litRows r)) (Z.to_nat (U i))) as [v|] eqn:Row;
      [|contradiction].
    specialize (Read i v Row). cbn [exprRecordFields] in Read.
    destruct (physicalExprLiteral m u i) as [w|]; [exists w;reflexivity|discriminate]. }
  exact (conj (One _ _ Low) (One _ _ High)).
Qed.

Definition read_rows A c m u read := rows A ExprKind (count (constructorSchema c) m u) read.
Lemma expr_rows A c (make : A -> exprNode) m u (read : word -> A) :
  (forall i, U i < U (count (constructorSchema c) m u) ->
    exprRecordFields c m u i = Some (make (read i))) ->
  ExprRowsObserved A (read_rows A c m u read) c make m u.
Proof.
  intro Read. split; [apply size|]. intros i value At.
  destruct (at_index _ _ _ _ _ _ At) as [Small Eq]. rewrite <- Eq. exact (Read i Small).
Qed.

Definition scalar c m u := read_rows word c m u
  (fun i => field (constructorSchema c) m u i (W 0)).
Definition packed c m u := read_rows _ c m u
  (fun i => (packedFieldLow (constructorSchema c) m u i, packedFieldHigh (constructorSchema c) m u i)).
Definition literals m u := read_rows _ CLit m u
  (fun i => match physicalExprLiteral m u i with Some value => value | None => ExprNat 0 end).
Definition expressions m u := ExprTables
  (scalar CBVar m u)
  (read_rows _ CFVar m u (fun i =>
    (field (constructorSchema CFVar) m u i (W 0), field (constructorSchema CFVar) m u i (W 1))))
  (scalar CSort m u)
  (packed CConst m u) (packed CApp m u) (packed CLam m u) (packed CForall m u)
  (read_rows _ CLet m u (fun i =>
    (packedFieldLow (constructorSchema CLet) m u i, packedFieldHigh (constructorSchema CLet) m u i,
      field (constructorSchema CLet) m u i (W 1))))
  (literals m u)
  (read_rows _ CProj m u (fun i =>
    (packedFieldLow (constructorSchema CProj) m u i, field (constructorSchema CProj) m u i (W 1),
      packedFieldHigh (constructorSchema CProj) m u i))).

Lemma expr_tier m u : ValidAt m u -> ExprTierObserved (expressions m u) m u.
Proof.
  intro ValidRows. constructor.
  all: cbn [expressions bvarRows fvarRows sortRows constRows appRows lamRows forallRows
    letRows litRows projRows scalar packed literals].
  all: apply expr_rows; intros i Inside; try reflexivity.
  destruct (ValidRows i Inside) as [value Read].
  cbn [exprRecordFields]. rewrite Read. reflexivity.
Qed.
Definition expr_graph m := ExprGraph (expressions m (W 0)) (expressions m (W 1)) (openFlag m).
Theorem expr_state m : Valid m -> ExprObserved (expr_graph m) m.
Proof.
  intros [Low High]. exact (conj eq_refl (conj (expr_tier _ _ Low) (expr_tier _ _ High))).
Qed.

Definition ExprStable m t := forall h node, physicalExprView m h = Some node ->
  physicalExprView t h = Some node.
Definition ListStable m t := forall h vs, physicalUniverseListView m h = Some vs ->
  physicalUniverseListView t h = Some vs.
Theorem list_grow x m t : UniverseListsObserved x m -> ListStable m t ->
  exists y, UniverseListsObserved y t /\ UniverseListViewsExtend x y.
Proof.
  intros Seen Keep. exists (list_graph t). split; [apply list_state|].
  intros h vs. rewrite <- (universe_list_view_readback _ _ _ Seen),
    <- (universe_list_view_readback _ _ _ (list_state t)). apply Keep.
Qed.
Theorem expr_grow x m t : ExprObserved x m -> Valid t -> ExprStable m t ->
  exists y, ExprObserved y t /\ ExprViewsExtend x y.
Proof.
  intros Seen Good Keep. exists (expr_graph t). split; [exact (expr_state _ Good)|].
  intros h node. rewrite <- (expr_view_readback _ _ _ Seen),
    <- (expr_view_readback _ _ _ (expr_state _ Good)). apply Keep.
Qed.
End AguaLPendingWorkerReadback.
Print Assumptions AguaLPendingWorkerReadback.list_state
  AguaLPendingWorkerReadback.expr_state AguaLPendingWorkerReadback.from_expr
  AguaLPendingWorkerReadback.list_grow AguaLPendingWorkerReadback.expr_grow.
