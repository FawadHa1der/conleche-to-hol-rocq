(** The small dependent recursor accepts a crossed pair of selector
    indices exactly at levels equivalent to zero. A graph interpretation
    where B observes a token in its index detects every other case. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import ConstantGraph FibreRec FibreBound LimitDecl LimitTelescope
  LimitDependent LimitRaised DualOpen GenericRank StratChain.
From Joint Require SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition probe (x:Val) : Val := fun t => t = atom /\ x tau.

Lemma probe_cont : continuous probe.
Proof.
  split.
  - intros X Y h t [e obs]. exact (conj e (h _ obs)).
  - intros J p ch t. split.
    + intros [e [k [a obs]]]. exists k. now repeat split.
    + intros [k [a [e obs]]]. split; [exact e|]. now exists k.
Qed.

Lemma probe_el x : El (U 0 0) (probe x).
Proof.
  split.
  - intros t [-> _]. left. auto.
  - intros s t [_ obs] [[_ ->]|[bad _]] _; [now split|lia].
Qed.

Section Semantics.
Variable ls : list nat.
Definition sorts u := U 0 (vlevel_eval ls u).
Definition family u := lam (PromoteGraph.T (sorts u)) probe.
Definition constants c us :=
  if name_eqb c nameB then family (hd VLZero us) else emp.

Lemma sem : Graph.Hierarchy sorts.
Proof.
  constructor.
  - intro u. apply u_sort.
  - intros u t e. unfold sorts. rewrite e. apply eqv_refl.
  - intros u t A B. exact (@u_pi 0 (vlevel_eval ls u) (vlevel_eval ls t) A B).
  - intros A x y. exact (@u_thin 0 0 A x y (le_n 0)).
Qed.

Lemma signature : ConstantGraph.signature sorts constants E.
Proof.
  intros W c ci us vs lookup _ _ len eq s.
  change ((if name_eqb c nameF then Some (vcv_const (recVal VLZero))
    else if name_eqb c nameR then Some (vcv_const rVal)
    else if name_eqb c nameL then Some (vcv_const lVal)
    else if name_eqb c nameB then Some (vcv_const bVal) else None) = Some ci) in lookup.
  assert (one : vc_uvars ci = 1).
  { repeat destruct (name_eqb _ _) in lookup; inversion lookup; reflexivity. }
  rewrite one in len. destruct us as [|u [|t us]]; try discriminate.
  inversion eq as [|x y l k e tail]; subst. split.
  - unfold constants,family,sorts. cbn [hd]. rewrite e. apply eqv_refl.
  - unfold constants. destruct (name_eqb c nameB) eqn:b; [|apply SparseSound.empty_el].
    apply name_eqb_eq in b. subst c. cbn in lookup. injection lookup as <-.
    change (El (pi (PromoteGraph.T (sorts u)) (fun _ => sorts VLZero)) (family u)).
    apply lam_el; [exact probe_cont|]. intros. apply probe_el.
Qed.

Lemma bind_valid G A x y b :
  ConstantGraph.Valid sorts constants (A::G) x y b ->
  ConstantGraph.Valid sorts constants G (VLam A x) (VLam A y) (VForallE A b).
Proof.
  intros a s g. cbn [ConstantGraph.denote]. split.
  - eapply lam_congr; [apply eqv_refl| |apply ConstantGraph.denote_cont].
    intros z t. exact (proj1 (a _ (ConstantGraph.extend g t))).
  - apply lam_el; [apply ConstantGraph.denote_cont|].
    intros z t. exact (proj2 (a _ (ConstantGraph.extend g t))).
Qed.

Definition model_motive u :=
  pi (PromoteGraph.T (sorts u)) (fun i => pi (app (family u) i) (fun _ => sorts VLZero)).

Lemma fibre_el u M i : El (model_motive u) M ->
  El (PromoteGraph.T (sorts u)) i -> El (sorts VLZero) (fib M i emp).
Proof.
  intros m hi.
  pose proof (regular_bind (@pi_mono) (@pi_sup)
    (app_regular (regular_fixed (family u)) (regular_index 0))
    (regular_fixed (sorts VLZero))) as reg.
  exact (app_el (@regular_cont _ (fun _ => emp) (regular_fixed (sorts VLZero)))
    (app_el (@regular_cont _ (fun _ => emp) reg) m hi)
    (SparseSound.empty_el _)).
Qed.

Lemma apps_empty f x A : (forall t, ~ f t) -> El A (app f x).
Proof.
  intro no. split; [intros t|intros t v]; intros [F [_ h]]; contradiction (no _ h).
Qed.

Lemma rules : ConstantGraph.rules sorts constants E.
Proof.
  intros W D df ks h _ len.
  change (df = rule VLZero (Q a) (R a) 0 \/ df = rule VLZero (P a) (L a) 1 \/ False) in h.
  destruct h as [->|[->|[]]]; destruct ks as [|u [|t ks]]; try discriminate;
    apply bind_valid; apply bind_valid; apply bind_valid;
    intros s [[[g m] x] y]; set (S := sorts u);
    change (El (model_motive u) (s 2)) in m;
    change (El (fib (s 2) (PromoteGraph.P S) emp) (s 1)) in x;
    change (El (fib (s 2) (PromoteGraph.Q S) emp) (s 0)) in y.
  - assert (e : El (fib (s 2) (PromoteGraph.Q S) emp)
       (app (app (app (app (app emp (s 2)) (s 1)) (s 0)) (PromoteGraph.Q S)) emp)).
    { apply apps_empty. intros t [a [_ [b [_ [c [_ [d [_ bad]]]]]]]]. exact bad. }
    exact (conj (@u_thin 0 0 _ _ _ (le_n 0) (fibre_el m (Q_el S)) e y) e).
  - assert (e : El (fib (s 2) (PromoteGraph.P S) emp)
       (app (app (app (app (app emp (s 2)) (s 1)) (s 0)) (PromoteGraph.P S)) emp)).
    { apply apps_empty. intros t [a [_ [b [_ [c [_ [d [_ bad]]]]]]]]. exact bad. }
    exact (conj (@u_thin 0 0 _ _ _ (le_n 0) (fibre_el m (P_el S)) e x) e).
Qed.

Theorem reflect_at W G u : VIsDefEqU E W G (lTy u) (rTy u) -> vlevel_eval ls u = 0.
Proof.
  intro h. destruct (Nat.eq_dec (vlevel_eval ls u) 0) as [z|nz]; [exact z|].
  pose proof (ConstantGraph.closed_eq sem signature rules h) as e.
  set (S := sorts u).
  change (eqv (app (family u) (PromoteGraph.P S)) (app (family u) (PromoteGraph.Q S))) in e.
  pose proof (eqv_trans (eqv_sym (beta probe_cont (P_el S)))
    (eqv_trans e (beta probe_cont (Q_el S)))) as test.
  pose proof (@observes_cut 0 (vlevel_eval ls u) ltac:(lia)) as obs.
  exact (False_rect _ (proj2 (excludes S)
    (proj2 (proj1 (test atom) (conj eq_refl (proj1 (observes obs))))))).
Qed.
End Semantics.

Lemma wf : VEnvWF E.
Proof. exact (VEnvDeclsWF_to_VEnvWF (@history VLZero I)). Qed.

(** For any ambient context, equality between the family applied to
    the two selector indices exactly coincides with level-zero. *)
Theorem family_exact W D u : vlevel_wf W u ->
  (VIsDefEqU E W D (lTy u) (rTy u) <-> vlevel_equiv u VLZero).
Proof.
  intro wu. split.
  - intros eq ls. exact (reflect_at ls eq).
  - intro z. pose proof (proj2 (projections_exact wf small_injective wu) z) as p.
    exists (VSort VLZero).
    exact (VDF_appDF (@LimitHistory.family_type E eq_refl W u wu D)
      (VIsDefEq_weak0 D (VEnvWF_closed wf) p)).
Qed.

Section Instance.
Context {W:nat} {u:VLevel} (wu:vlevel_wf W u).
Let ok := Forall_cons u wu (Forall_nil _).
Let D := map (vinstL [u]) G.

Lemma context_wf : VCtxWF E W D.
Proof.
  pose proof (base VLZero) as h.
  exact (strat_cons (strat_cons (@strat_cons E W [] _ _ I
    (VIsDefEq_instL ok (@tm E VLZero h I)))
    (VIsDefEq_instL ok (@tleft E VLZero h))) (VIsDefEq_instL ok (@tright E VLZero h))).
Qed.

Lemma requires_zero b :
  VExprWF E W D (vinstL [u] (X b (negb b))) -> vlevel_equiv u VLZero.
Proof.
  intros [T app]. apply (proj1 (family_exact D wu)).
  pose proof (base VLZero) as h.
  pose proof (@partial E VLZero I eq_refl) as f.
  destruct (VHasType_app_inv wf context_wf app) as [A [R [fn arg]]].
  destruct b.
  - pose proof (VIsDefEq_instL ok (VHasType_app f (tq _))) as partial_call.
    destruct (VIsDefEqU_forallE_inv wf small_injective context_wf
      (VIsDefEq_uniqU wf small_injective context_wf fn partial_call)) as [[s dom] _].
    exact (VIsDefEq_uniqU wf small_injective context_wf (VIsDefEq_instL ok (tl h G))
      (VDF_defeqDF dom arg)).
  - pose proof (VIsDefEq_instL ok (VHasType_app f (tp _))) as partial_call.
    destruct (VIsDefEqU_forallE_inv wf small_injective context_wf
      (VIsDefEq_uniqU wf small_injective context_wf fn partial_call)) as [[s dom] _].
    exact (VIsDefEqU_symm (VIsDefEq_uniqU wf small_injective context_wf
      (VIsDefEq_instL ok (tr h G)) (VDF_defeqDF dom arg))).
Qed.

Theorem branch_eq b i : (b = i \/ vlevel_equiv u VLZero) ->
  VIsDefEq E W D (vinstL [u] (X b i)) (Y b) (vinstL [u] (Z b b)).
Proof.
  pose proof (VIsDefEq_instL ok (open_iota b)) as normal.
  intros [<-|z]; [now destruct b|].
  pose proof (base VLZero) as h.
  pose proof (VIsDefEq_instL ok (@partial E VLZero I eq_refl)) as f.
  pose proof (VIsDefEq_weak0 D (VEnvWF_closed wf)
    (proj2 (projections_exact wf small_injective wu) z)) as pq.
  destruct b,i; try exact normal.
  - exact (VDF_trans (VDF_symm (VDF_appDF (VDF_appDF f pq)
      (VIsDefEq_instL ok (tl h G)))) normal).
  - exact (VDF_trans (VDF_symm (VDF_appDF (VDF_appDF f (VDF_symm pq))
      (VIsDefEq_instL ok (tr h G)))) normal).
Qed.

Theorem type_exact b i :
  VExprWF E W D (vinstL [u] (X b i)) <-> b = i \/ vlevel_equiv u VLZero.
Proof.
  split.
  - intro ty. destruct b,i; try now left.
    + right. exact (@requires_zero true ty).
    + right. exact (@requires_zero false ty).
  - intro p. eexists. exact (VIsDefEq_refl_l (branch_eq p)).
Qed.
End Instance.

Print Assumptions probe_cont.
Print Assumptions probe_el.
Print Assumptions sem.
Print Assumptions signature.
Print Assumptions bind_valid.
Print Assumptions fibre_el.
Print Assumptions apps_empty.
Print Assumptions rules.
Print Assumptions reflect_at.
Print Assumptions wf.
Print Assumptions family_exact.
Print Assumptions context_wf.
Print Assumptions requires_zero.
Print Assumptions branch_eq.
Print Assumptions type_exact.
