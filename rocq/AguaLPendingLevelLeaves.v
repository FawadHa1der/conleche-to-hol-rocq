(** Audit each level family separately. Ordinary statements keep both
    tiers, both count cells, the generation, the mode and the associated
    metadata array. The only exceptional call is its complete intern;
    direct calls to the corresponding push are disallowed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLProtectedControlIndex AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLPendingPersistentCode AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLProtectedControlIndex AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingLevelLeaves.
Record watch := Watch {
  root : string; writer : string; argc : nat; target : constructor; column : nat
}.
Definition shape w := constructorSchema (target w).
Definition ordinary w f := AguaLPendingPersistentCode.active f &&
  negb (String.eqb f (writer w)) && negb (String.eqb f (root w)).
Definition away w a := negb (Nat.eqb a (recordArray (shape w))) &&
  negb (Nat.eqb a (slotArray (shape w))) && negb (Nat.eqb a (column w)).
Definition safe_index w i :=
  controlCellIndexSafe (W 62) i && controlCellIndexSafe (W 1) i &&
  controlCellIndexSafe (add (countAddress (shape w)) (W 0)) i &&
  controlCellIndexSafe (add (countAddress (shape w)) (W 1)) i.
Fixpoint accepts w c :=
  match c with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 a i _ => away w a && (negb (Nat.eqb a 1) || safe_index w i)
  | St64T a _ _ _ | St32T a _ _ _ => away w a && negb (Nat.eqb a 1)
  | Seq a b | Ite _ a b => accepts w a && accepts w b
  | While _ a => accepts w a
  | Call _ f args => ordinary w f ||
      (String.eqb f (root w) && Nat.eqb (List.length args) (argc w))
  | _ => false
  end.
Definition check w (p : program) := forallb
  (fun e => negb (ordinary w (fst e)) || accepts w (body (snd e))) p.
Lemma closed w p : check w p = true ->
  forall f fd, ordinary w f = true -> lookup p f = Some fd -> accepts w (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program f fd Good Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as Eq. subst fd. rewrite Good in Head. exact Head.
  - exact (IH Tail _ _ Good Find).
Qed.
Definition Still w m t :=
  StoreReadFrame (shape w) m t /\
  forall u, words t (tierA (column w) u) = words m (tierA (column w) u).
Lemma update w m d j v :
  away w (arr d) = true ->
  (d = tier0 1 -> j <> W 62 /\ j <> W 1 /\
    j <> add (countAddress (shape w)) (W 0) /\ j <> add (countAddress (shape w)) (W 1)) ->
  Still w m (set64 m d j v).
Proof.
  unfold away. rewrite !andb_true_iff,!negb_true_iff,!Nat.eqb_neq.
  intros [[R S] C] Separate.
  assert (Cell : forall i, (d = tier0 1 -> j <> i) ->
      readWord (set64 m d j v) (tier0 1) i = readWord m (tier0 1) i).
  { intros i Index. destruct (Nat.eq_dec (arr d) 1) as [One|Other].
    - destruct d as [a b]. cbn [arr] in One. subst a. destruct b.
      + apply read_word_set64_other. discriminate.
      + apply read_word_set64_index. exact (Index eq_refl).
    - apply read_word_set64_other. intro Same. apply Other. rewrite <- Same. reflexivity. }
  split.
  - constructor.
    + apply size_set64.
    + apply Cell. intro Eq. exact (proj1 (Separate Eq)).
    + apply Cell. intro Eq. exact (proj1 (proj2 (Separate Eq))).
    + intros u Bound. unfold count. apply Cell. intro Eq.
      destruct (tier_small_cases _ Bound) as [ -> | -> ].
      * exact (proj1 (proj2 (proj2 (Separate Eq)))).
      * exact (proj2 (proj2 (proj2 (Separate Eq)))).
    + intros u. split; apply words_set64_other; intro Same; subst d; [exact (R eq_refl)|exact (S eq_refl)].
  - intro u. apply words_set64_other. intro Same. subst d. exact (C eq_refl).
Qed.
Lemma plain w s a i j v : accepts w (St64 a i (Const v)) = true ->
  evalE i s = Ok j -> Still w (heap s) (set64 (heap s) (tier0 a) j v).
Proof.
  cbn [accepts]. intros Safe Index. apply andb_true_iff in Safe as [Outside Test].
  apply update; [exact Outside|]. intro Same. apply (f_equal arr) in Same.
  change (a = 1%nat) in Same. subst a. change (safe_index w i = true) in Test.
  unfold safe_index in Test. rewrite !andb_true_iff in Test. destruct Test as [[[A B] C] D].
  exact (conj (control_cell_index_safe _ i s j A Index)
    (conj (control_cell_index_safe _ i s j B Index)
      (conj (control_cell_index_safe _ i s j C Index) (control_cell_index_safe _ i s j D Index)))).
Qed.
Lemma tier w a u m j v :
  away w a && negb (Nat.eqb a 1) = true ->
  Still w m (set64 m (tierA a u) j v).
Proof.
  intros Safe. apply andb_true_iff in Safe as [Outside Apart].
  apply negb_true_iff in Apart. apply Nat.eqb_neq in Apart.
  apply update; [exact Outside|]. intro Same. exfalso. exact (Apart (f_equal arr Same)).
Qed.

Section Traversal.
Variable spec : watch.
Variable P : mem -> mem -> Prop.
Definition Leaves := forall k args s values t,
  List.length args = argc spec ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) (root spec) args s = Ok (values,t) ->
  P (heap s) (heap t).
Hypothesis Program : check spec AguaCheckerSourceProgram = true.
Hypothesis Quiet : forall m t, Still spec m t -> P m t.
Hypothesis Trans : forall m t u, P m t -> P t u -> P m u.
Hypothesis Exceptional : Leaves.
Local Opaque AguaCheckerSourceProgram.
Definition Sound k := forall c s r t, accepts spec c = true ->
  exec AguaCheckerSourceProgram k c s = Ok (r,t) -> P (heap s) (heap t).
Lemma refl m : P m m.
Proof.
  apply Quiet. split; [constructor|intro u;reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros;reflexivity.
  - intro u. split;reflexivity.
Qed.
Lemma call k f args s vs t : Sound k -> ordinary spec f = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) f args s = Ok (vs,t) ->
  P (heap s) (heap t).
Proof.
  intros Step Allowed Run. unfold invoke in Run.
  destruct (lookup AguaCheckerSourceProgram f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r u] [Body Result]]. inversion Result; subst vs t.
  exact (Step _ _ _ _ (closed _ _ Program _ _ Allowed Lookup) Body).
Qed.
Lemma next k : Sound k -> forall c s r t, accepts spec c = true ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (r,t) ->
  P (heap s) (heap t).
Proof.
  intros IH c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|g e|a u i e|dest di source si n|dest di source si n|x source i e classes|a u i e];
    intros s r t Safe Run; cbn [accepts] in Safe; try discriminate Safe; cbn [step] in Run.
  - inversion Run; subst. apply refl.
  - destruct (bind_ok Run) as [v [Value Result]]. inversion Result; subst. apply refl.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate]. inversion Result; subst.
    apply Quiet. exact (plain spec s a i j v Safe Index).
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHc _ _ _ C First) as Keep. destruct sig.
    + exact (Trans _ _ _ Keep (IHd _ _ _ D Rest)).
    + inversion Rest; subst. exact Keep.
    + inversion Rest; subst. exact Keep.
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [value [Condition Branch]].
    destruct value; [exact (IHc _ _ _ C Branch)|exact (IHd _ _ _ D Branch)].
  - destruct (bind_ok Run) as [value [Condition Branch]]. destruct value.
    + destruct (bind_ok Branch) as [[sig mid] [Body Rest]]. pose proof (IHc _ _ _ Safe Body) as Keep.
      destruct sig.
      * exact (Trans _ _ _ Keep (IH (While b c) mid r t Safe Rest)).
      * inversion Rest; subst. exact Keep.
      * inversion Rest; subst. exact Keep.
    + inversion Branch; subst. apply refl.
  - inversion Run; subst. apply refl.
  - destruct (bind_ok Run) as [vs [Values Result]]. inversion Result; subst. apply refl.
  - destruct (bind_ok Run) as [vs [Args Rest]]. destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    inversion Result; subst. rewrite setLocs_heap. apply orb_true_iff in Safe as [Good|Other].
    + exact (call _ _ _ _ _ _ IH Good Call).
    + apply andb_true_iff in Other as [Leaf Accepted].
      apply String.eqb_eq in Leaf. subst f. apply Nat.eqb_eq in Accepted.
      rewrite <- (@AguaLInlineBody.eval_args_length _ _ _ Args) in Accepted.
      exact (Exceptional k _ _ _ _ Accepted Call).
  - destruct (bind_ok Run) as [v [Value Impossible]]. discriminate.
  - destruct (bind_ok Run) as [w [Tier Rest0]]. destruct (bind_ok Rest0) as [j [Index Rest1]].
    destruct (bind_ok Rest1) as [v [Value Result]].
    destruct (bound j (words (heap s) (tierA a w))); [|discriminate]. inversion Result; subst.
    apply Quiet. exact (tier spec a w (heap s) j v Safe).
  - destruct (bind_ok Run) as [w [Tier Rest0]]. destruct (bind_ok Rest0) as [j [Index Rest1]].
    destruct (bind_ok Rest1) as [v [Value Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a w))))%Z); [|discriminate].
    inversion Result; subst.
    apply Quiet. cbn [setHeap heap]. unfold set32. apply tier. exact Safe.
Qed.
Lemma sound k : Sound k.
Proof.
  induction k as [|k IH]; intros c s r t Safe Run; [discriminate|].
  rewrite exec_unroll in Run. exact (next k IH _ _ _ _ Safe Run).
Qed.
Theorem effect k f args s vs t : ordinary spec f = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) f args s = Ok (vs,t) ->
  P (heap s) (heap t).
Proof. exact (call k f args s vs t (sound k)). Qed.
End Traversal.
End AguaLPendingLevelLeaves.
Print Assumptions AguaLPendingLevelLeaves.effect.

Module AguaLPendingLevelStoreRule.
Import AguaLPendingLevelLeaves.
Section Transfer.
Variable A : Type.
Variable store : mem -> A -> Prop.
Definition Keeps m t := forall old, store m old -> exists new, store t new.
Lemma trans m t u : Keeps m t -> Keeps t u -> Keeps m u.
Proof.
  intros Before After old H. destruct (Before _ H) as [mid Store]. exact (After _ Store).
Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem worker w k v g s vs t :
  check w AguaCheckerSourceProgram = true ->
  ordinary w "check_value_group" = true ->
  (forall m u old, Still w m u -> store m old -> store u old) ->
  Leaves w Keeps ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "check_value_group" [v;g] s = Ok (vs,t) ->
  Keeps (heap s) (heap t).
Proof.
  intros Program Root Quiet Leaf Run.
  exact (effect w Keeps Program (fun m u F old H => ex_intro _ old (Quiet m u old F H))
    trans Leaf k "check_value_group" [v;g] s vs t Root Run).
Qed.
End Transfer.
End AguaLPendingLevelStoreRule.
Print Assumptions AguaLPendingLevelStoreRule.worker.
