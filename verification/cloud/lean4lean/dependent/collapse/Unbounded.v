(** A cofinal family of proof-irrelevant universes destroys all typing
    distinctions. This argument uses neither cumulativity nor a syntax
    for level subtraction. It suffices to bound just one symbolic sort. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import TraceCollapse CollapseExact PureMoreTransport PullTrace
  ProofBranches Elimination EliminationExact ErasedRank StratPositive StratChain StratClosed.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** The two large products of flatten_rule have type Sort (u+2).
    Compare them as constant functions from Sort (d+1) with d >= u+1.
    Sort d gives a point at which to apply both functions. *)
Lemma high_erasure E d :
  VEnvWF E -> vlevel_wf 1 d -> vlevel_le (VLSucc (VLParam 0)) d ->
  erased_rank E 1 (VLSucc (VLSucc d)) -> Derivable E flatten_rule.
Proof.
  intros wf wd big erase.
  set (A := VSort (VLSucc d)).
  set (u := VLParam 0).
  set (T := VSort (VLSucc (VLSucc u))).
  pose proof (VHasType_sort E 1 [] (VLSucc d) wd) as dom.
  pose proof (VHasType_sort E 1 [] d wd) as point.
  assert (ty : VHasType E 1 [] (VForallE A T) (VSort (VLSucc (VLSucc d)))).
  { eapply VDF_defeqDF; [|exact (VHasType_forallE dom
      (VHasType_sort E 1 [A] (VLSucc (VLSucc u)) (Nat.lt_0_succ 0)))].
    apply VDF_sortDF; [split;[exact wd|exact (Nat.lt_0_succ 0)]|exact wd|].
    intro ls. specialize (big ls). unfold u. cbn in *. lia. }
  destruct (flatten_wf E) as [l [r _]].
  pose proof (VIsDefEq_weak A (VEnvWF_closed wf) l) as x.
  pose proof (VIsDefEq_weak A (VEnvWF_closed wf) r) as y.
  pose proof (erase [] _ _ _ I ty (VHasType_lam dom x) (VHasType_lam dom y)) as eq.
  pose proof (VDF_trans (VDF_symm (VDF_beta x point))
    (VDF_trans (VDF_appDF eq point) (VDF_beta y point))) as out.
  rewrite !vinst0_vlift in out. exact out.
Qed.

Definition collapsed E :=
  forall U G x y T, VCtxWF E U G ->
    (VIsDefEq E U G x y T <->
      Legal E U (length G) x /\ Legal E U (length G) y /\ Legal E U (length G) T).

Theorem flatten_exact E : VEnvWF E -> (Derivable E flatten_rule <-> collapsed E).
Proof.
  intro wf. split.
  - intros h U G x y T wg.
    destruct (proj2 (conservative_rules [flatten_rule] wf)
      (fun df p => match p with
      | or_introl e => eq_rect _ (Derivable E) h _ e
      | or_intror f => False_rect _ f end)) as [wf' [to back]].
    rewrite !(@Branches.legal_unchanged E flatten_rule), <-
      (@collapse_exact (venv_add_defeq E flatten_rule) wf' (or_introl eq_refl)
        U G x y T (theory_context to wg)).
    split; [apply to|apply back].
  - intro h. apply (proj2 (h 1 [] _ _ _ I)). cbn. repeat split; lia.
Qed.

Theorem collapse_iff_erasure E :
  VEnvWF E -> (collapsed E <-> forall U v, vlevel_wf U v -> erased_rank E U v).
Proof.
  intro wf. split.
  - intros h U v wv G T x y wg t a b. apply (proj2 (h _ _ _ _ _ wg)).
    split; [exact (expression_legal wf wg (ex_intro _ _ a))|].
    split; [exact (expression_legal wf wg (ex_intro _ _ b))|exact (expression_legal wf wg (ex_intro _ _ t))].
  - intro h. apply (proj1 (flatten_exact wf)).
    exact (@high_erasure E (VLSucc (VLParam 0)) wf (Nat.lt_0_succ 0)
      (vlevel_le_refl _) (h 1 (VLSucc (VLSucc (VLSucc (VLParam 0)))) (Nat.lt_0_succ 0))).
Qed.

(** For each well-scoped expression, replacing all parameters by one
    sufficiently large expression yields a numeral or that expression
    plus an offset. This classification is uniform in the replacement. *)
Fixpoint plus_level (n : nat) (x : VLevel) :=
  match n with 0 => x | S k => VLSucc (plus_level k x) end.

Lemma plus_eval n x ls : vlevel_eval ls (plus_level n x) = n + vlevel_eval ls x.
Proof. induction n; cbn; congruence. Qed.

Lemma plus_wf n U x : vlevel_wf U x -> vlevel_wf U (plus_level n x).
Proof. induction n; cbn; auto. Qed.

Definition unbounded v := forall n, exists ls, n <= vlevel_eval ls v.

(** A stronger induction invariant needs no threshold. Along the diagonal
    t > 0 the evaluated level is max(c, t + k) or a constant. *)
Definition diagonal U v t := vlevel_eval (repeat t U) v.

Lemma diagonal_shape U v :
  vlevel_wf U v ->
  (exists c, forall ls, vlevel_eval ls v <= c) /\
    (exists c, forall t, 0 < t -> diagonal U v t = c) \/
  (exists c k, forall t, 0 < t -> diagonal U v t = Nat.max c (k + t)).
Proof.
  induction v as [|v ih|a ia b ib|a ia b ib|i]; cbn [vlevel_wf]; unfold diagonal in *.
  - intros _. left. split; exists 0; cbn; auto.
  - intro w. destruct (ih w) as [[[c hc] [d hd]]|[c [k h]]].
    + left. split; [exists (S c);intro ls;cbn; specialize (hc ls);lia|].
      exists (S d); intros t ht; cbn. now rewrite hd.
    + right. exists (S c), (S k). intros t ht; cbn. now rewrite h.
  - intros [wa wb].
    destruct (ia wa) as [[[c hc] [d hd]]|[c [k h]]];
    destruct (ib wb) as [[[e he] [f hf]]|[e [j q]]].
    + left. split.
      * exists (Nat.max c e);intro ls;cbn; specialize (hc ls); specialize (he ls);lia.
      * exists (Nat.max d f). intros t ht; cbn. now rewrite hd, hf.
    + right. exists (Nat.max d e),j. intros t ht; cbn. rewrite hd,q by assumption. lia.
    + right. exists (Nat.max c f),k. intros t ht; cbn. rewrite h,hf by assumption. lia.
    + right. exists (Nat.max c e),(Nat.max k j).
      intros t ht; cbn. rewrite h,q by assumption. lia.
  - intros [wa wb].
    destruct (ib wb) as [[[e he] [f hf]]|[e [j q]]].
    + destruct f.
      * assert (z : vlevel_equiv b VLZero).
        { apply (strat_rank_zero wb). exact (hf 1 (Nat.lt_0_succ 0)). }
        left. split; exists 0.
        -- intro ls;cbn. now rewrite z.
        -- intros t ht;cbn. now rewrite z.
      * destruct (ia wa) as [[[c hc] [d hd]]|[c [k h]]].
        -- left. split.
           ++ exists (Nat.max c e);intro ls;cbn. specialize (hc ls); specialize (he ls).
              unfold vlevel_imax_nat. destruct (vlevel_eval ls b);lia.
           ++ exists (Nat.max d (S f)). intros t ht; cbn. now rewrite hd,hf.
        -- right. exists (Nat.max c (S f)),k. intros t ht; cbn.
           rewrite h,hf by assumption. unfold vlevel_imax_nat. lia.
    + destruct (ia wa) as [[[c hc] [d hd]]|[c [k h]]].
      * right. exists (Nat.max d e),j. intros t ht; cbn. rewrite hd,q by assumption.
        unfold vlevel_imax_nat. destruct (Nat.max e (j+t)) eqn:bound;lia.
      * right. exists (Nat.max c e),(Nat.max k j). intros t ht; cbn. rewrite h,q by assumption.
        unfold vlevel_imax_nat. destruct (Nat.max e (j+t)) eqn:bound;lia.
  - intro hi. right. exists 0,0. intros t _. cbn. now rewrite nth_repeat_lt.
Qed.

Lemma diagonal_shift U v :
  vlevel_wf U v -> unbounded v ->
  exists m d, vlevel_wf 1 m /\ vlevel_wf 1 d /\
    vlevel_le (VLSucc (VLParam 0)) d /\
    vlevel_equiv (VLSucc (VLSucc d)) (vlevel_inst (repeat m U) v).
Proof.
  intros w un. destruct (diagonal_shape w) as [[[c bound] _]|[c [k h]]].
  - destruct (un (S c)) as [ls big]. specialize (bound ls). lia.
  - set (x := VLParam 0).
    exists (plus_level (S (S (S c))) x), (plus_level (S (k+c)) x).
    assert (wx : vlevel_wf 1 x) by exact (Nat.lt_0_succ 0).
    split; [now apply plus_wf|]. split; [now apply plus_wf|].
    split.
    + intro ls. change (S (vlevel_eval ls x) <= vlevel_eval ls (plus_level (S (k+c)) x)). rewrite plus_eval. lia.
    + intro ls. rewrite vlevel_inst_eval, map_repeat, plus_eval.
      unfold diagonal in h. rewrite h by lia.
      cbn [vlevel_eval]. rewrite plus_eval. lia.
Qed.

Theorem unbounded_erases_all E U v :
  VEnvWF E -> vlevel_wf U v -> unbounded v -> erased_instances E U v -> collapsed E.
Proof.
  intros wf w un irr.
  destruct (diagonal_shift w un) as [m [d [wm [wd [big eq]]]]].
  assert (ok : Forall (vlevel_wf 1) (repeat m U)).
  { apply Forall_forall. intros a ha. apply repeat_spec in ha. now subst a. }
  specialize (irr 1 _ (repeat_length m U) ok).
  apply (proj1 (flatten_exact wf)). apply (@high_erasure E d wf wd big).
  intros G T x y wg ty a b. apply (irr _ _ _ _ wg); try assumption.
  exact (VDF_defeqDF (@VDF_sortDF E 1 G (VLSucc (VLSucc d)) _ wd (vlevel_inst_wf_any v ok) eq) ty).
Qed.

Theorem unbounded_recursor E U v :
  vlevel_wf U v -> unbounded v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  collapsed E.
Proof.
  intros w un add.
  exact (unbounded_erases_all (VEnvDeclsWF_to_VEnvWF (Elim.step w add))
    w un (recursor_erases w add)).
Qed.

Corollary one_dependent_recursor :
  exists E, VEnvDeclsWF [VDInduct (Elim.decl 1 (VLParam 0))] E /\ collapsed E.
Proof.
  assert (w : vlevel_wf 1 (VLParam 0)) by exact (Nat.lt_0_succ 0).
  destruct (exists_addInduct (Elim.declaration_wf w)) as [E add].
  exists E. split; [exact (Elim.step w add)|].
  refine (unbounded_recursor w _ add). intro n. exists [n]. apply Nat.le_refl.
Qed.

Print Assumptions high_erasure.
Print Assumptions flatten_exact.
Print Assumptions collapse_iff_erasure.
Print Assumptions diagonal_shape.
Print Assumptions diagonal_shift.
Print Assumptions unbounded_erases_all.
Print Assumptions unbounded_recursor.
Print Assumptions one_dependent_recursor.
