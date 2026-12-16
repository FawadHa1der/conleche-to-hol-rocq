(** Prove a composable heap effect through every successful worker call.
    A footprint protects one physical array family and one control word.
    Exceptional functions are checked at their real call sites. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLHeapUpdateDomains AguaLArenaMemory AguaLProtectedControlIndex
  AguaLPendingPersistentCode AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLHeapUpdateDomains AguaLArenaMemory AguaLProtectedControlIndex.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLeaves.

Record Policy := PolicyFor {
  family : nat;
  cursor : word;
  disabled : string -> bool;
  leaf : string -> bool;
  admits : string -> list expr -> bool
}.
Definition ordinary spec f := AguaLPendingPersistentCode.active f && negb (disabled spec f) && negb (leaf spec f).
Fixpoint accepts spec c :=
  match c with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 a i _ => negb (Nat.eqb a (family spec)) &&
       (negb (Nat.eqb a 1) || controlCellIndexSafe (cursor spec) i)
  | St64T a _ _ _ | St32T a _ _ _ => negb (Nat.eqb a (family spec)) && negb (Nat.eqb a 1)
  | Seq a b | Ite _ a b => accepts spec a && accepts spec b
  | While _ a => accepts spec a
  | Call _ f args => ordinary spec f || (leaf spec f && admits spec f args)
  | _ => false
  end.
Definition check spec (p : program) := forallb
  (fun e => negb (ordinary spec (fst e)) || accepts spec (body (snd e))) p.
Lemma closed spec p : check spec p = true ->
  forall f fd, ordinary spec f = true -> lookup p f = Some fd -> accepts spec (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program f fd Good Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as Eq. subst fd. rewrite Good in Head. exact Head.
  - exact (IH Tail _ _ Good Find).
Qed.
Definition Still spec m t :=
  readWord t (tier0 1) (cursor spec) = readWord m (tier0 1) (cursor spec) /\
  forall a, arr a = family spec -> words t a = words m a.
Lemma change_other spec m t d : WordHeapUpdate m t d -> arr d <> family spec ->
  arr d <> 1%nat -> Still spec m t.
Proof.
  intros Update Different Away. split.
  - unfold readWord. rewrite (word_update_other Update); [reflexivity|].
    intro E. exact (Away (f_equal arr (eq_sym E))).
  - intros a Family. apply (word_update_other Update). intro E. subst a. contradiction.
Qed.
Lemma plain spec s a i j v : accepts spec (St64 a i (Const v)) = true ->
  evalE i s = Ok j -> Still spec (heap s) (set64 (heap s) (tier0 a) j v).
Proof.
  cbn [accepts]. intros Safe Index. apply andb_true_iff in Safe as [Outside Test].
  apply negb_true_iff in Outside. apply Nat.eqb_neq in Outside.
  destruct (Nat.eq_dec a 1) as [One|Apart].
  - subst a. split.
    + apply read_word_set64_index.
      exact (control_cell_index_safe (cursor spec) i s j Test Index).
    + intros q Family. apply (word_update_other (set64_heap_update _ _ _ _)).
      intro E. subst q. exact (Outside Family).
  - exact (change_other spec _ _ (tier0 a) (set64_heap_update _ _ _ _) Outside Apart).
Qed.
Lemma tier spec a u m t :
  negb (Nat.eqb a (family spec)) && negb (Nat.eqb a 1) = true ->
  WordHeapUpdate m t (tierA a u) -> Still spec m t.
Proof.
  intros Safe Update. apply andb_true_iff in Safe as [Outside Apart].
  apply negb_true_iff in Outside. apply negb_true_iff in Apart.
  apply Nat.eqb_neq in Outside. apply Nat.eqb_neq in Apart.
  exact (change_other spec _ _ _ Update Outside Apart).
Qed.

Section Traversal.
Variable spec : Policy.
Variable P : mem -> mem -> Prop.
Definition Leaves := forall k f es args s values t,
  leaf spec f = true -> admits spec f es = true -> evalArgs es s = Ok args ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) f args s = Ok (values,t) ->
  P (heap s) (heap t).
Hypothesis Program : check spec AguaCheckerSourceProgram = true.
Hypothesis Quiet : forall m t, Still spec m t -> P m t.
Hypothesis Trans : forall m t u, P m t -> P t u -> P m u.
Hypothesis Exceptional : Leaves.
Local Opaque AguaCheckerSourceProgram.
Definition Sound k := forall c s r t, accepts spec c = true ->
  exec AguaCheckerSourceProgram k c s = Ok (r,t) -> P (heap s) (heap t).
Lemma refl m : P m m.
Proof. apply Quiet. split; intros; reflexivity. Qed.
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
      exact (Exceptional k _ _ _ _ _ _ Leaf Accepted Args Call).
  - destruct (bind_ok Run) as [v [Value Impossible]]. discriminate.
  - destruct (bind_ok Run) as [w [Tier Rest0]]. destruct (bind_ok Rest0) as [j [Index Rest1]].
    destruct (bind_ok Rest1) as [v [Value Result]].
    destruct (bound j (words (heap s) (tierA a w))); [|discriminate]. inversion Result; subst.
    apply Quiet. exact (tier spec a w _ _ Safe (set64_heap_update _ _ _ _)).
  - destruct (bind_ok Run) as [w [Tier Rest0]]. destruct (bind_ok Rest0) as [j [Index Rest1]].
    destruct (bind_ok Rest1) as [v [Value Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a w))))%Z); [|discriminate].
    inversion Result; subst.
    apply Quiet. exact (tier spec a w _ _ Safe (set32_heap_update _ _ _ _)).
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
End AguaLPendingWorkerLeaves.
Print Assumptions AguaLPendingWorkerLeaves.effect.
