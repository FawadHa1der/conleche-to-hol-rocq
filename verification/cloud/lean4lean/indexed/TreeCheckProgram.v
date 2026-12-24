(** Arbitrary application trees of independently annotated identities.
    Every such expression normalizes. The declarative and executable
    criteria for typability coincide, with a separate comparison cost.
    The rightmost identity is the reduct regardless of those criteria. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory
  StrongTyping InjectivityPreservation.
From Joint Require Import Arrows ArrowReader ArrowMachine ArrowControl
  TreeCheck TreeCheckCall CallReader LabelledProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive term :=
| single (a:tree)
| ap (f x:term).

Fixpoint source t :=
  match t with
  | single a => ident a
  | ap f x => app (source f) (source x)
  end.

Definition out t := emit bottom (source t).
Definition view t := labelled B (source t).

Fixpoint tip t :=
  match t with
  | single a => a
  | ap _ x => tip x
  end.

Fixpoint steps t :=
  match t with
  | single _ => 0
  | ap f x => steps f + S (steps x)
  end.

Fixpoint good t :=
  match t with
  | single _ => true
  | ap f x => good f && good x && match_type (tip f) (tip x)
  end.

Fixpoint budget t :=
  match t with
  | single _ => 1
  | ap f x => Nat.max (Nat.max (budget f) (budget x)) (cost (tip f) (target (tip x)))
  end.

Lemma scoped t k : Arrows.scoped k (source t).
Proof.
  induction t; cbn [Arrows.scoped source ident]; [lia|auto].
Qed.
Lemma read_out t ps k : read ps k (out t) = Some (view t).
Proof. apply emit_read; [intro; reflexivity|apply scoped]. Qed.
Lemma supported t env : core_supported env (out t) = true.
Proof. exact (read_supported (read_out t [] 0) env). Qed.
Lemma grow t : 1 <= budget t.
Proof. induction t; cbn [budget]; lia. Qed.

Section Reduction.
Context (env:environment) (ps:list name) (g:Syntax.context).

Lemma batch a x xs n :
  core (S n) env ps g (core_apps (iden a) (x::xs)) =
  core n env ps g (core_apps x xs).
Proof.
  change (iden a) with (ELam NameAnon BDefault (T a) (EBVar 0)).
  rewrite (@apply_batch env ps g NameAnon BDefault (T a) (EBVar 0) x xs n).
  destruct xs; reflexivity.
Qed.

Lemma strip t : forall xs n,
  core n env ps g (core_apps (out t) xs) =
  if steps t <=? n
  then core (n - steps t) env ps g (core_apps (iden (tip t)) xs)
  else Decline OutOfFuel.
Proof.
  induction t as [a|f l x r]; intros xs n.
  - cbn [steps tip]. rewrite Nat.sub_0_r. reflexivity.
  - change (core_apps (out (ap f x)) xs) with (core_apps (out f) (out x::xs)).
    cbn [tip steps]. rewrite l.
    destruct (Nat.leb_spec (steps f) n).
    + destruct (n - steps f) as [|k] eqn:d.
      * destruct (Nat.leb_spec (steps f + S (steps x)) n); [lia|reflexivity].
      * rewrite batch, r. replace (n - (steps f + S (steps x))) with (k - steps x) by lia.
        destruct (Nat.leb_spec (steps x) k), (Nat.leb_spec (steps f + S (steps x)) n);
          try reflexivity; lia.
    + destruct (Nat.leb_spec (steps f + S (steps x)) n); [lia|reflexivity].
Qed.

Theorem reduction t n : whnf n env ps g (out t) =
  timed (S (steps t)) n (iden (tip t)).
Proof.
  assert (p : program g (out t)) by
    (exists 0,bottom,(source t); split; [intro; lia|split; [apply scoped|reflexivity]]).
  rewrite (public_core ps n p (supported t env)).
  change (out t) with (core_apps (out t) []) at 1.
  rewrite strip. unfold timed.
  destruct (Nat.leb_spec (steps t) n), (Nat.leb_spec (S (steps t)) n);
    try lia; try reflexivity.
  all: destruct (n - steps t) eqn:d; [try lia;reflexivity|try lia;reflexivity].
Qed.
End Reduction.

Section Declarative.
Context {E:VEnv} {U:nat} {G:list VExpr} (wf:VEnvWF E).

Lemma atom_type a : VHasType E U G (fn a) (A (target a)).
Proof.
  exact (VHasType_lam (formed U G a wf)
    (@VDF_bvar E U _ _ _ (VLookupZero (A a) G))).
Qed.

Theorem typed t : good t = true -> VHasType E U G (view t) (A (target (tip t))).
Proof.
  induction t as [a|f l x r].
  - intro. apply atom_type.
  - cbn [good tip]. rewrite !andb_true_iff. intros [[u v] w].
    apply shape_exact in w. specialize (l u). specialize (r v).
    change (VHasType E U G (view f) (VForallE (A (tip f)) (vlift (A (tip f))))) in l.
    rewrite w in l. pose proof (VHasType_app l r) as h. rewrite vinst0_vlift in h. exact h.
Qed.

Theorem same_result t : good t = true ->
  VIsDefEq E U G (view t) (fn (tip t)) (A (target (tip t))).
Proof.
  intro h. exact (VDF_proofIrrel (formed U G (target (tip t)) wf) (typed h) (atom_type _)).
Qed.

Context (inj:DefEqInjectivity E) (valid:VCtxWF E U G).

Theorem exact_type t : VExprWF E U G (view t) <-> good t = true.
Proof.
  split; [|intro h; eexists; apply typed; assumption].
  induction t as [a|f l x r]; [reflexivity|].
  intros [C h]. change (VHasType E U G (VApp (view f) (view x)) C) in h.
  destruct (VHasType_app_inv wf valid h) as [D [R [u v]]].
  specialize (l (ex_intro _ _ u)). specialize (r (ex_intro _ _ v)).
  cbn [good]. rewrite l,r. cbn [andb]. apply shape_exact.
  destruct (VIsDefEqU_forallE_inv wf inj valid
    (VIsDefEq_uniqU wf inj valid u (typed l))) as [[k dom] _].
  exact (@syntactic E U wf inj (tip f) (target (tip x)) G valid
    (VIsDefEq_uniqU wf inj valid (VDF_defeqDF dom v) (typed r))).
Qed.
End Declarative.

Lemma shape_expr a : forall b, same_shape a b = true -> T a = T b.
Proof.
  induction a as [i|x l y r]; intros [j|a b] h; try discriminate; try reflexivity.
  cbn [same_shape] in h. apply andb_true_iff in h as [u v]. rewrite !join, (l a u), (r b v).
  reflexivity.
Qed.

Lemma ordinary t : is_eager_reduce_argument (out t) = false.
Proof. destruct t as [a|[a|[a|f x] y] z]; reflexivity. Qed.

Section Checker.
Context (env:environment) (ps:list name) (g:Syntax.context).

Definition run_step n c t := infer_step (checker n env ps) n env ps c g (out t).

Lemma ap_step n c f x :
  run_step n c (ap f x) =
    (ft <- run_step n c f ;;
     ft <- whnf_method (checker n env ps) g ft ;;
     match ft with
     | EPi _ _ domain body =>
       ignored <- if c then
          atype <- run_step n true x ;;
          ok <- cmp env ps n g domain atype ;; require ok TypeMismatch
          else Accept tt ;;
       Accept (instantiate body (out x))
     | _ => Reject ExpectedPi
     end).
Proof.
  unfold run_step. change (out (ap f x)) with (EApp (out f) (out x)).
  cbn [infer_step]. unfold application_type_defeq. now rewrite ordinary.
Qed.

Lemma short_step t : run_step 0 true t = Decline OutOfFuel.
Proof.
  induction t as [a|f l x r].
  - exact (checked_id env ps g a 1).
  - rewrite ap_step,l. reflexivity.
Qed.

Lemma compound_step f x n :
  run_step (S n) true f = Accept (T (target (tip f))) ->
  run_step (S n) true x = Accept (T (target (tip x))) ->
  run_step (S n) true (ap f x) =
  if cost (tip f) (target (tip x)) <=? S n
  then verdict (tip f) (tip x)
  else Decline OutOfFuel.
Proof.
  intros u v. rewrite ap_step,u,v. cbn [bind]. rewrite id_head, target_pi.
  cbn [bind]. rewrite conversion. unfold instantiate. rewrite fixed.
  unfold timed, verdict, match_type.
  destruct (cost (tip f) (target (tip x)) <=? S n); [|reflexivity].
  destruct (same_shape (tip f) (target (tip x))); reflexivity.
Qed.

Lemma step_exact t : forall n ty,
  run_step n true t = Accept ty <->
  budget t <= n /\ good t = true /\ ty = T (target (tip t)).
Proof.
  induction t as [a|f l x r]; intros [|n] ty.
  all: try (rewrite short_step; split; [discriminate|intros [bad _]; exfalso;
       exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (grow _) bad))]).
  - change (run_step (S n) true (single a)) with
      (infer_step (checker (S n) env ps) (S n) env ps true g (iden a)).
    rewrite step_id. cbn [budget good tip]. intuition (try lia; congruence).
  - split.
    + intro h.
      assert (u : run_step (S n) true f = Accept (T (target (tip f)))).
      { rewrite ap_step in h.
        destruct (run_step (S n) true f) as [z| |] eqn:e; try discriminate.
        destruct (proj1 (l _ _ ) e) as [_ [_ ->]]. reflexivity. }
      assert (v : run_step (S n) true x = Accept (T (target (tip x)))).
      { rewrite ap_step, u in h. cbn [bind] in h. rewrite id_head, target_pi in h.
        cbn [bind] in h.
        destruct (run_step (S n) true x) as [z| |] eqn:e; try discriminate.
        destruct (proj1 (r _ _ ) e) as [_ [_ ->]]. reflexivity. }
      rewrite (compound_step u v) in h.
      destruct (Nat.leb_spec (cost (tip f) (target (tip x))) (S n)); [|discriminate].
      unfold verdict in h. destruct (match_type (tip f) (tip x)) eqn:m; [|discriminate].
      destruct (proj1 (l _ _) u) as [a [b _]], (proj1 (r _ _) v) as [c [d _]].
      injection h as <-. cbn [good tip budget]. rewrite b,d,m. split; [lia|].
      split; [reflexivity|apply shape_expr; exact m].
    + cbn [budget good tip]. rewrite !andb_true_iff. intros [room [[[a b] m] ->]].
      rewrite compound_step; [|apply l; split; [lia|auto]|apply r; split; [lia|auto]].
      rewrite (proj2 (Nat.leb_le (cost (tip f) (target (tip x))) (S n)) ltac:(lia)). unfold verdict. rewrite m.
      f_equal. apply shape_expr. exact m.
Qed.

Theorem infer_exact t n ty :
  infer n env ps g (out t) = Accept ty <->
  S (budget t) <= n /\ good t = true /\ ty = T (target (tip t)).
Proof.
  destruct n; [split;[discriminate|intros [bad _];lia]|].
  rewrite <- Nat.succ_le_mono. apply step_exact.
Qed.


Theorem unchecked_step t n : good t = true ->
  infer_type_method (checker (S (S n)) env ps) g (out t) =
    Accept (T (target (tip t))).
Proof.
  change (infer_type_method (checker (S (S n)) env ps) g (out t)) with
    (run_step (S n) false t).
  induction t as [a|f l x r].
  - intro. apply step_id.
  - cbn [good tip]. rewrite !andb_true_iff. intros [[u v] m].
    rewrite ap_step, (l u). cbn [bind]. rewrite id_head,target_pi.
    cbn [bind]. unfold instantiate. rewrite fixed. f_equal. apply shape_expr. exact m.
Qed.

Definition result_type t := target (tip t).
Definition self_cost t := cost (result_type t) (result_type t).
Definition raw_cost t :=
  S (Nat.max 2 (Nat.max (depth (result_type t)) (self_cost t))).
Definition threshold t := Nat.max (S (budget t)) (raw_cost t).

Lemma self_match t : same_shape (result_type t) (result_type t) = true.
Proof. apply shape_exact. reflexivity. Qed.

Lemma app_probe rec n f x b :
  core_quick rec n g (out (ap f x)) (iden b) = Accept None.
Proof. reflexivity. Qed.

Lemma cmp_probe t n :
  defeq_method (inference_only (checker n env ps)) g (T (result_type t))
    (T (result_type t)) = timed (self_cost t) n true.
Proof. unfold self_cost. rewrite <- (self_match t) at 1. exact (conversion env ps _ _ _ _). Qed.

Lemma short_unchecked f x : run_step 0 false (ap f x) = Decline OutOfFuel.
Proof.
  revert x. induction f as [a|f l y r]; intro x; [reflexivity|].
  rewrite ap_step,l. reflexivity.
Qed.

Theorem raw_app f x n : good (ap f x) = true ->
  defeq n env ps g (out (ap f x)) (iden (tip (ap f x))) =
  timed (raw_cost (ap f x)) n true.
Proof.
  intro h. destruct n; [reflexivity|].
  unfold defeq. rewrite supported,id_supported. cbn [andb].
  change (defeq_method (checker (S n) env ps) g ?t ?s) with
    (defeq_step (checker n env ps) n env ps g t s).
  unfold defeq_step. rewrite app_probe.
  assert (e : core_true_shortcut (inference_only (checker n env ps)) env g
    (out (ap f x)) (iden (tip (ap f x))) = Accept false) by reflexivity.
  rewrite e. cbn [bind]. unfold core_proof_irrel. rewrite unchecked.
  unfold raw_cost.
  destruct n as [|[|n]].
  - unfold timed. destruct (Nat.leb_spec (S (Nat.max 2 (Nat.max (depth (result_type (ap f x))) (self_cost (ap f x))))) 1);
      [lia|reflexivity].
  - change (infer_type_method (checker 1 env ps) g (out (ap f x))) with
      (run_step 0 false (ap f x)).
    rewrite short_unchecked. unfold timed.
    destruct (Nat.leb_spec (S (Nat.max 2 (Nat.max (depth (result_type (ap f x))) (self_cost (ap f x))))) 2);
      [lia|reflexivity].
  - rewrite (unchecked_step _ h),unchecked_id. cbn [bind].
    rewrite sort_tree. cbn [bind]. rewrite proof_level.
    change (target (tip (ap f x))) with (result_type (ap f x)).
    rewrite cmp_probe. unfold timed.
    repeat match goal with |- context [?x <=? ?y] => destruct (Nat.leb_spec x y) end;
      try reflexivity; lia.
Qed.

Lemma check_types t n :
  defeq n env ps g (T (result_type t)) (T (result_type t)) =
  timed (self_cost t) n true.
Proof. rewrite type_comparison, self_match. reflexivity. Qed.

Lemma require_infer t n :
  check_defeq n env ps g (out t) (iden (tip t)) = Accept tt ->
  S (budget t) <= n /\ good t = true.
Proof.
  unfold check_defeq. destruct (infer n env ps g (out t)) as [ty| |] eqn:e;
    try discriminate. apply infer_exact in e. tauto.
Qed.

Lemma checked_region f x n : S (budget (ap f x)) <= n -> good (ap f x) = true ->
  check_defeq n env ps g (out (ap f x)) (iden (tip (ap f x))) =
  timed (raw_cost (ap f x)) n tt.
Proof.
  intros k h. unfold check_defeq.
  rewrite (proj2 (infer_exact (ap f x) n (T (result_type (ap f x)))) (conj k (conj h eq_refl))).
  rewrite checked_id.
  unfold timed at 1. pose proof (grow (ap f x)).
  rewrite (proj2 (Nat.leb_le 2 n) ltac:(lia)). cbn [bind].
  change (target (tip (ap f x))) with (result_type (ap f x)).
  rewrite check_types,(raw_app n h).
  unfold timed,raw_cost.
  repeat match goal with |- context [?x <=? ?y] => destruct (Nat.leb_spec x y) end;
    try reflexivity; lia.
Qed.

Theorem checked_exact f x n :
  check_defeq n env ps g (out (ap f x)) (iden (tip (ap f x))) = Accept tt <->
  threshold (ap f x) <= n /\ good (ap f x) = true.
Proof.
  unfold threshold. split.
  - intro eq. destruct (@require_infer _ _ eq) as [k h].
    rewrite (@checked_region _ _ _ k h) in eq. unfold timed in eq.
    destruct (Nat.leb_spec (raw_cost (ap f x)) n); [split; [lia|exact h]|discriminate].
  - intros [k h]. rewrite checked_region; [|lia|assumption].
    unfold timed. destruct (Nat.leb_spec (raw_cost (ap f x)) n); [reflexivity|lia].
Qed.
End Checker.

Theorem sufficient env ps g t n : budget t <= n ->
  run_step env ps g n true t =
    if good t then Accept (T (result_type t)) else Reject TypeMismatch.
Proof.
  intro room. destruct (good t) eqn:m; [apply step_exact; auto|].
  revert n room m. induction t as [a|f l x r]; intros n room bad; [discriminate|].
  cbn [budget] in room. cbn [good] in bad.
  destruct n as [|n]; [pose proof (grow x); lia|].
  destruct (good f) eqn:u; [|rewrite ap_step, l; [reflexivity|lia|reflexivity]].
  assert (left : run_step env ps g (S n) true f = Accept (T (target (tip f))))
    by (apply step_exact; split; [lia|auto]).
  destruct (good x) eqn:v.
  - rewrite compound_step; [|exact left|apply step_exact; split; [lia|auto]].
    rewrite (proj2 (Nat.leb_le (cost (tip f) (target (tip x))) (S n)) ltac:(lia)).
    cbn [andb] in bad. unfold verdict. now rewrite bad.
  - rewrite ap_step,left,r; [|lia|reflexivity]. cbn [bind]. rewrite id_head,target_pi. reflexivity.
Qed.

Theorem rejects env ps g t n : good t = false -> S (budget t) <= n ->
  infer n env ps g (out t) = Reject TypeMismatch /\
  check_defeq n env ps g (out t) (iden (tip t)) = Reject TypeMismatch.
Proof.
  intros bad room. destruct n; [lia|].
  assert (h : infer (S n) env ps g (out t) = Reject TypeMismatch).
  { change (run_step env ps g n true t = Reject TypeMismatch).
    rewrite sufficient; [now rewrite bad|lia]. }
  split; [exact h|unfold check_defeq; rewrite h; reflexivity].
Qed.

Section Bridge.
Context {E:VEnv} {U:nat} {G:list VExpr} (wf:VEnvWF E)
  (inj:DefEqInjectivity E) (valid:VCtxWF E U G).

Theorem inference_agreement env ps g t n :
  (exists ty, infer n env ps g (out t) = Accept ty) <->
  S (budget t) <= n /\ VExprWF E U G (view t).
Proof.
  rewrite (exact_type wf inj valid t).
  split.
  - intros [ty ok]. apply infer_exact in ok. tauto.
  - intros [k h]. eexists. apply infer_exact. now repeat split.
Qed.

Theorem comparison_agreement env ps g f x n :
  let t := ap f x in
  check_defeq n env ps g (out t) (iden (tip t)) = Accept tt <->
  threshold t <= n /\
    VIsDefEq E U G (view t) (fn (tip t)) (A (result_type t)).
Proof.
  intro t. unfold t. rewrite checked_exact. split.
  - intros [k h]. split; [exact k|apply same_result; assumption].
  - intros [k eq]. split; [exact k|]. apply (exact_type wf inj valid).
    eexists. exact (VIsDefEq_refl_l eq).
Qed.
End Bridge.

(** A fixed annotation alphabet gives an unbounded separation. The
    checked comparison can succeed while public weak-head reduction
    still runs out of fuel at an arbitrarily larger allowance. *)
Definition base := leaf 0.
Fixpoint chain (n:nat) :=
  match n with
  | 0 => single base
  | S k => ap (single (target base)) (chain k)
  end.

Lemma chain_facts n : tip (chain n) = base /\ steps (chain n) = n /\
    good (chain n) = true /\ budget (chain n) = 1.
Proof.
  induction n as [|n [a [b [c d]]]]; [repeat split|].
  cbn [chain tip steps good budget]. rewrite a,b,c,d. repeat split.
Qed.

Theorem separation env ps g n :
  let t := chain (3+n) in
  infer 2 env ps g (out t) = Accept (T (target base)) /\
  check_defeq 3 env ps g (out t) (iden base) = Accept tt /\
  whnf (3+n) env ps g (out t) = Decline OutOfFuel /\
  whnf (4+n) env ps g (out t) = Accept (iden base).
Proof.
  intro t. destruct (chain_facts (3+n)) as [a [b [c d]]]. fold t in a,b,c,d.
  split.
  - apply infer_exact. rewrite a,c,d. repeat split; constructor.
  - split.
    + rewrite <- a.
      assert (h : threshold t <= 3).
      { unfold threshold,raw_cost,self_cost,result_type. rewrite d,a. reflexivity. }
      exact (proj2 (checked_exact env ps g (single (target base)) (chain (2+n)) 3) (conj h c)).
    + rewrite !reduction,b,a. unfold timed.
      rewrite (proj2 (Nat.leb_gt (S (3+n)) (3+n)) ltac:(lia)).
      change (4+n) with (S (3+n)). rewrite Nat.leb_refl. auto.
Qed.

Print Assumptions source.
Print Assumptions out.
Print Assumptions view.
Print Assumptions tip.
Print Assumptions steps.
Print Assumptions good.
Print Assumptions budget.
Print Assumptions scoped.
Print Assumptions read_out.
Print Assumptions supported.
Print Assumptions grow.
Print Assumptions batch.
Print Assumptions strip.
Print Assumptions reduction.
Print Assumptions atom_type.
Print Assumptions typed.
Print Assumptions same_result.
Print Assumptions exact_type.
Print Assumptions shape_expr.
Print Assumptions ordinary.
Print Assumptions run_step.
Print Assumptions ap_step.
Print Assumptions short_step.
Print Assumptions compound_step.
Print Assumptions step_exact.
Print Assumptions infer_exact.
Print Assumptions unchecked_step.
Print Assumptions result_type.
Print Assumptions self_cost.
Print Assumptions raw_cost.
Print Assumptions threshold.
Print Assumptions self_match.
Print Assumptions app_probe.
Print Assumptions cmp_probe.
Print Assumptions short_unchecked.
Print Assumptions raw_app.
Print Assumptions check_types.
Print Assumptions require_infer.
Print Assumptions checked_region.
Print Assumptions checked_exact.
Print Assumptions sufficient.
Print Assumptions rejects.
Print Assumptions inference_agreement.
Print Assumptions comparison_agreement.
Print Assumptions base.
Print Assumptions chain.
Print Assumptions chain_facts.
Print Assumptions separation.
