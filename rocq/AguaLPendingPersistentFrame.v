(** Successful worker calls preserve the actual tier-zero arrays and
    counters. The source guard still needs the real scratch-enable read.
    Pool payloads in array zero are treated separately. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLHeapUpdateDomains AguaLArenaMemory AguaLPendingPersistentCode AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLHeapUpdateDomains AguaLArenaMemory AguaLPendingPersistentCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingPersistentFrame.

Definition Frame m t :=
  (forall i, protected i = true -> readWord t (tier0 1) i = readWord m (tier0 1) i) /\
  forall a, watched a = true -> words t (tier0 a) = words m (tier0 a).
Definition Post fixed s t := Frame (heap s) (heap t) /\ Locked fixed t.
Definition Sound (k : stmt -> state -> result (signal * state)) :=
  forall fixed c s r t, safe fixed c = true -> Locked fixed s ->
    k c s = Ok (r,t) -> Post fixed s t.

Lemma same m : Frame m m.
Proof. split; intros; reflexivity. Qed.
Lemma compose m t u : Frame m t -> Frame t u -> Frame m u.
Proof.
  intros [A B] [C D]. split.
  - intros i Safe. exact (eq_trans (C i Safe) (A i Safe)).
  - intros a Safe. exact (eq_trans (D a Safe) (B a Safe)).
Qed.
Lemma flag m t : Frame m t -> opened m -> opened t.
Proof. intros [Ctl _] Start. unfold opened. rewrite (Ctl (W 1) eq_refl). exact Start. Qed.
Lemma store fixed s m :
  Locked fixed s -> Frame (heap s) m -> Post fixed s (setHeap s m).
Proof. intros [On At] Keep. exact (conj Keep (conj (flag _ _ Keep On) At)). Qed.
Lemma post_refl fixed s : Locked fixed s -> Post fixed s s.
Proof. intro L. exact (conj (same _) L). Qed.
Lemma post_next fixed s t u : Post fixed s t -> Post fixed t u -> Post fixed s u.
Proof. intros [A _] [B Lock]. exact (conj (compose _ _ _ A B) Lock). Qed.
Lemma word_change m t d :
  WordHeapUpdate m t d -> tier0 1 <> d ->
  (forall a, watched a = true -> tier0 a <> d) -> Frame m t.
Proof.
  intros Update Ctl Other. split.
  - intros i _. unfold readWord. rewrite (word_update_other Update); [reflexivity|exact Ctl].
  - intros a Seen. apply (word_update_other Update). exact (Other a Seen).
Qed.

Lemma plain fixed s a i j v :
  Locked fixed s -> (if Nat.eqb a 1 then index_ok fixed i else negb (watched a)) = true ->
  evalE i s = Ok j -> Frame (heap s) (set64 (heap s) (tier0 a) j v).
Proof.
  intros L Safe Index. destruct (Nat.eqb a 1) eqn:One.
  - apply Nat.eqb_eq in One. subst a. split.
    + intros x Seen. apply read_word_set64_index. intro Same. subst j.
      rewrite (index_safe _ _ _ _ L Safe Index) in Seen. discriminate.
    + intros b Seen. apply (word_update_other (set64_heap_update _ _ _ _)).
      intro Same. apply (f_equal arr) in Same. change (b = 1%nat) in Same. subst b. discriminate.
  - apply Nat.eqb_neq in One. apply negb_true_iff in Safe.
    apply (word_change _ _ _ (set64_heap_update _ _ _ _)).
    + intro Same. apply One. exact (f_equal arr (eq_sym Same)).
    + intros b Seen Same. apply (f_equal arr) in Same. change (b = a) in Same.
      subst b. rewrite Safe in Seen. discriminate.
Qed.

Lemma tier_change fixed s a u w m :
  Locked fixed s -> tier_ok fixed a u = true -> evalE u s = Ok w ->
  WordHeapUpdate (heap s) m (tierA a w) -> Frame (heap s) m.
Proof.
  intros [_ At] Safe Eval Update. unfold tier_ok in Safe. apply andb_true_iff in Safe as [One Select].
  apply negb_true_iff in One. apply Nat.eqb_neq in One. apply (word_change _ _ _ Update).
  - intro Same. apply One. exact (f_equal arr (eq_sym Same)).
  - intros b Seen Same. pose proof (f_equal arr Same) as Array. change (b = a) in Array. subst b.
    rewrite Seen in Select. cbn [negb orb] in Select. apply andb_true_iff in Select as [Fixed Var0].
    destruct u as [z|x|op l r|j y|j y|j|j|cmp l r|data y|g|j t y|j t|source y|j t y|j t y high];
      try discriminate Var0.
    destruct x; [|discriminate]. cbn [evalE] in Eval. injection Eval as E. subst w.
    rewrite (At Fixed) in Same. apply (f_equal hi) in Same. discriminate.
Qed.
Lemma first_tier args s vs :
  first_one args = true -> evalArgs args s = Ok vs -> hd (W 0) vs = W 1.
Proof.
  intros Test Run. destruct args as [|e es]; [discriminate|]. destruct e; try discriminate Test.
  cbn [first_one] in Test. apply X64Words.eqb_spec in Test.
  cbn [evalArgs evalE bind] in Run. destruct (evalArgs es s); [|discriminate].
  injection Run as Same. subst vs. exact Test.
Qed.
Lemma invoke_frame p k f vs s rs t :
  check p = true -> Sound k -> active f = true -> (push f = true -> hd (W 0) vs = W 1) ->
  opened (heap s) -> invoke p k f vs s = Ok (rs,t) -> Frame (heap s) (heap t).
Proof.
  intros Program Step Allowed Tier Flag Run. unfold invoke in Run.
  destruct (lookup p f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r u] [Body Result]]. inversion Result; subst rs t.
  assert (Mode : Locked (push f) (State (heap s) (localsInit vs))).
  { split; [exact Flag|]. intro IsPush. specialize (Tier IsPush). destruct vs; exact Tier. }
  exact (proj1 (Step _ _ _ _ _ (closed p Program f fd Allowed Lookup) Mode Body)).
Qed.

Lemma step_sound p k : check p = true -> Sound k -> Sound (step p k).
Proof.
  intros Program Step fixed c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
    intros s r t Safe L Run; cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - inversion Run; subst. exact (post_refl _ _ L).
  - destruct (bind_ok Run) as [v [Value Result]]. inversion Result; subst.
    split; [apply same|]. split; [exact (proj1 L)|].
    intro Fixed. subst fixed. destruct x; [discriminate|]. exact (proj2 L eq_refl).
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate]. inversion Result; subst.
    apply (store _ _ _ L). exact (plain fixed s a i j v L Safe Index).
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHc _ _ _ C L First) as Keep. destruct sig.
    + apply orb_true_iff in D as [Ends|Good].
      * exfalso. exact (exits_no_normal _ _ _ _ _ (proj1 L) Ends First).
      * exact (post_next _ _ _ _ Keep (IHd _ _ _ Good (proj2 Keep) Rest)).
    + inversion Rest; subst. exact Keep.
    + inversion Rest; subst. exact Keep.
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [value [Condition Branch]].
    destruct value; [exact (IHc _ _ _ C L Branch)|exact (IHd _ _ _ D L Branch)].
  - destruct (bind_ok Run) as [value [Condition Branch]]. destruct value.
    + destruct (bind_ok Branch) as [[sig mid] [Body Rest]]. pose proof (IHc _ _ _ Safe L Body) as Keep.
      destruct sig.
      * exact (post_next _ _ _ _ Keep (Step fixed (While b c) mid r t Safe (proj2 Keep) Rest)).
      * inversion Rest; subst. exact Keep.
      * inversion Rest; subst. exact Keep.
    + inversion Branch; subst. exact (post_refl _ _ L).
  - inversion Run; subst. exact (post_refl _ _ L).
  - destruct (bind_ok Run) as [vs [Values Result]]. inversion Result; subst. exact (post_refl _ _ L).
  - apply andb_true_iff in Safe as [Allowed Test]. apply andb_true_iff in Allowed as [Free Active].
    apply negb_true_iff in Free. subst fixed.
    destruct (bind_ok Run) as [vs [Args Rest]]. destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    assert (One : push f = true -> hd (W 0) vs = W 1).
    { intro Push. rewrite Push in Test. exact (first_tier args _ _ Test Args). }
    pose proof (invoke_frame _ _ _ _ _ _ _ Program Step Active One (proj1 L) Call) as Keep.
    inversion Result; subst. unfold Post,Locked. rewrite setLocs_heap.
    split; [exact Keep|]. split; [exact (flag _ _ Keep (proj1 L))|discriminate].
  - destruct (bind_ok Run) as [v [Value Impossible]]. discriminate.
  - destruct (bind_ok Run) as [u [Tier Rest0]]. destruct (bind_ok Rest0) as [j [Index Rest1]].
    destruct (bind_ok Rest1) as [v [Value Result]].
    destruct (bound j (words (heap s) (tierA a u))); [|discriminate]. inversion Result; subst.
    apply (store _ _ _ L). exact (tier_change _ _ _ _ _ _ L Safe Tier (set64_heap_update _ _ _ _)).
  - destruct (bind_ok Run) as [u [Tier Rest0]]. destruct (bind_ok Rest0) as [j [Index Rest1]].
    destruct (bind_ok Rest1) as [v [Value Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a u))))%Z); [|discriminate].
    inversion Result; subst.
    apply (store _ _ _ L). exact (tier_change _ _ _ _ _ _ L Safe Tier (set32_heap_update _ _ _ _)).
Qed.
Theorem exec_sound p k : check p = true -> Sound (exec p k).
Proof.
  intro Program. induction k as [|k IH].
  - intros fixed c s r t Safe L Run. discriminate.
  - apply step_sound; assumption.
Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem worker k v g s vs t : opened (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "check_value_group" [v;g] s = Ok (vs,t) ->
  Frame (heap s) (heap t).
Proof.
  intros Flag Run. exact (invoke_frame _ _ "check_value_group" _ _ _ _ AguaLPendingPersistentCode.checked
    (exec_sound _ k AguaLPendingPersistentCode.checked) eq_refl ltac:(discriminate) Flag Run).
Qed.
Theorem defeq k args s vs t : opened (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "defeq" args s = Ok (vs,t) ->
  Frame (heap s) (heap t).
Proof.
  intros Flag Run. exact (invoke_frame _ _ "defeq" _ _ _ _ AguaLPendingPersistentCode.checked
    (exec_sound _ k AguaLPendingPersistentCode.checked) eq_refl ltac:(discriminate) Flag Run).
Qed.

End AguaLPendingPersistentFrame.
Print Assumptions AguaLPendingPersistentFrame.worker AguaLPendingPersistentFrame.defeq.
