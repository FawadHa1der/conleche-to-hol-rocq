(** Build physical row observations at the return of a worker. These are
    row tables, with no claim about the table's unused lookup or derived
    columns. Universe-list rows always decode. Expression rows need just
    the two legal stored literal discriminators. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFields
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFields
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingReadTables.

Definition rows {A I D : Type} c m u (f : word -> A) : table A I D :=
  Table (map (fun n => f (W (Z.of_nat n)))
    (seq 0 (Z.to_nat (U (count (constructorSchema c) m u))))) [] [].
Definition on m := negb (X64Words.eqb (readWord m (tier0 1) (W 1)) (W 0)).
Definition lists m u : universeListRows := rows CLevels m u (universeListRecord m u).
Definition listGraph m := UniverseListGraph (lists m (W 0)) (lists m (W 1)) (on m).

Local Opaque U W count field constructorSchema.
Lemma size A I D c m u f :
  U (count (constructorSchema c) m u) =
    Z.of_nat (List.length (nodes (@rows A I D c m u f))).
Proof.
  cbn [rows nodes]. rewrite length_map,length_seq,Z2Nat.id; [reflexivity|apply (proj1 (U_range _))].
Qed.
Lemma row A I D c m u f i key :
  nth_error (nodes (@rows A I D c m u f)) (Z.to_nat (U i)) = Some key ->
  U i < U (count (constructorSchema c) m u) /\ key = f i.
Proof.
  cbn [rows nodes]. rewrite nth_error_map,nth_error_seq.
  destruct (Z.to_nat (U i) <? Z.to_nat (U (count (constructorSchema c) m u)))%nat eqn:InRange;
    [|discriminate].
  apply Nat.ltb_lt in InRange. pose proof (U_range i) as Ibound.
  pose proof (U_range (count (constructorSchema c) m u)) as Cbound.
  intro Equal. change (Some (f (W (Z.of_nat (Z.to_nat (U i))))) = Some key) in Equal.
  rewrite Z2Nat.id,W_U in Equal by lia. split; [lia|congruence].
Qed.
Theorem list_observation m : UniverseListsObserved (listGraph m) m.
Proof.
  split; [reflexivity|]. split; constructor; [apply size| |apply size|].
  - intros i key At. symmetry. exact (proj2 (row (list word) (handle LevelsKind) word
      CLevels m (W 0) (universeListRecord m (W 0)) i key At)).
  - intros i key At. symmetry. exact (proj2 (row (list word) (handle LevelsKind) word
      CLevels m (W 1) (universeListRecord m (W 1)) i key At)).
Qed.

Definition Legal m u := forall i,
  U i < U (count (constructorSchema CLit) m u) ->
  field (constructorSchema CLit) m u i (W 0) = W 0 \/
  field (constructorSchema CLit) m u i (W 0) = W 1.
Lemma observed_legal old m u : ExprTierObserved old m u -> Legal m u.
Proof.
  intros E i Live. destruct (expr_lits _ _ _ E) as [Count Fields].
  rewrite Count in Live.
  destruct (nth_error (nodes (litRows old)) (Z.to_nat (U i))) as [lit|] eqn:At.
  - specialize (Fields i lit At). cbn [exprRecordFields] in Fields.
    unfold physicalExprLiteral in Fields.
    destruct (X64Words.eqb (field (constructorSchema CLit) m u i (W 0)) (W 0)) eqn:Zero.
    + left. now apply X64Words.eqb_spec.
    + destruct (X64Words.eqb (field (constructorSchema CLit) m u i (W 0)) (W 1)) eqn:One;
        [right; now apply X64Words.eqb_spec|discriminate].
  - apply nth_error_None in At. pose proof (U_range i). lia.
Qed.

Definition lit m u i :=
  match physicalExprLiteral m u i with Some x => x | None => ExprNat O end.
Lemma literal m u i : Legal m u -> U i < U (count (constructorSchema CLit) m u) ->
  physicalExprLiteral m u i = Some (lit m u i).
Proof.
  intros Good Live. unfold lit,physicalExprLiteral.
  destruct (Good _ Live) as [Zero|One].
  - rewrite Zero,X64Words.eqb_refl. reflexivity.
  - rewrite One,(X64Words.eqb_refl (W 1)).
    destruct (X64Words.eqb (W 1) (W 0)); reflexivity.
Qed.

Definition pair c m u i :=
  (packedFieldLow (constructorSchema c) m u i,packedFieldHigh (constructorSchema c) m u i).
Definition exprs m u := ExprTables
  (rows CBVar m u (fun i => field (constructorSchema CBVar) m u i (W 0)))
  (rows CFVar m u (fun i => (field (constructorSchema CFVar) m u i (W 0),
                              field (constructorSchema CFVar) m u i (W 1))))
  (rows CSort m u (fun i => field (constructorSchema CSort) m u i (W 0)))
  (rows CConst m u (pair CConst m u))
  (rows CApp m u (pair CApp m u))
  (rows CLam m u (pair CLam m u))
  (rows CForall m u (pair CForall m u))
  (rows CLet m u (fun i => (pair CLet m u i,field (constructorSchema CLet) m u i (W 1))))
  (rows CLit m u (lit m u))
  (rows CProj m u (fun i => (packedFieldLow (constructorSchema CProj) m u i,
                            field (constructorSchema CProj) m u i (W 1),
                            packedFieldHigh (constructorSchema CProj) m u i))).
Definition expressionGraph m := ExprGraph (exprs m (W 0)) (exprs m (W 1)) (on m).

Lemma build (A : Type) c m u (f : word -> A) (make : A -> exprNode) :
  (forall i, U i < U (count (constructorSchema c) m u) ->
    exprRecordFields c m u i = Some (make (f i))) ->
  ExprRowsObserved A (rows c m u f) c make m u.
Proof.
  intro Build. split; [apply size|]. intros i key At.
  destruct (row _ _ _ _ _ _ _ _ _ At) as [Live Eq]. subst key. exact (Build i Live).
Qed.
Theorem expression_tier m u : Legal m u -> ExprTierObserved (exprs m u) m u.
Proof.
  intro Good. constructor; cbn [exprs bvarRows fvarRows sortRows constRows appRows
    lamRows forallRows letRows litRows projRows]; apply build; intros i Live; try reflexivity.
  cbn [exprRecordFields]. rewrite (literal m u i Good Live). reflexivity.
Qed.
Theorem expression_observation m : Legal m (W 0) -> Legal m (W 1) ->
  ExprObserved (expressionGraph m) m.
Proof. intros P S. split; [reflexivity|]. split; apply expression_tier; assumption. Qed.

End AguaLPendingReadTables.
Print Assumptions AguaLPendingReadTables.list_observation AguaLPendingReadTables.observed_legal
  AguaLPendingReadTables.expression_observation.
