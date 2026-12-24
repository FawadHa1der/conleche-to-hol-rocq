(** Application trees with independently annotated identities and both
    saturated projections. Every term has a deterministic answer. A
    projection consumes one machine round for its two binders, pays only
    for the selected subtree in weak-head reduction, but must type both. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory
  StrongTyping InjectivityPreservation.
From Joint Require Import Arrows ArrowReader ArrowMachine ArrowControl
  TreeCheck TreeCheckCall CallReader LabelledProgram TreeCheckProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition pick {X} (left:bool) (x y:X) := if left then x else y.
Definition proj (left:bool) (a b:tree) := lam a (lam b (var (pick left 1 0))).

Inductive term :=
| single (a:tree)
| ap (f x:term)
| branch (left:bool) (a b:tree) (x y:term).

Fixpoint source t :=
  match t with
  | single a => ident a
  | ap f x => app (source f) (source x)
  | branch i a b x y => app (app (proj i a b) (source x)) (source y)
  end.
Definition out t := emit bottom (source t).
Definition view t := labelled B (source t).

Fixpoint tip t :=
  match t with
  | single a => a
  | ap _ x => tip x
  | branch i _ _ x y => pick i (tip x) (tip y)
  end.

Fixpoint steps t :=
  match t with
  | single _ => 0
  | ap f x => steps f + S (steps x)
  | branch i _ _ x y => S (pick i (steps x) (steps y))
  end.

Definition fits a b x y := match_type a (tip x) && match_type b (tip y).

Fixpoint good t :=
  match t with
  | single _ => true
  | ap f x => good f && good x && match_type (tip f) (tip x)
  | branch _ a b x y => good x && good y && fits a b x y
  end.

Definition price a x := cost a (target (tip x)).
Fixpoint budget t :=
  match t with
  | single _ => 1
  | ap f x => Nat.max (Nat.max (budget f) (budget x)) (price (tip f) x)
  | branch _ a b x y =>
      Nat.max (Nat.max (budget x) (budget y)) (Nat.max (price a x) (price b y))
  end.

Lemma scoped t k : Arrows.scoped k (source t).
Proof.
  induction t; cbn [Arrows.scoped source ident proj]; [lia|auto|].
  unfold pick. destruct left; tauto || (repeat split; first [assumption|lia]).
Qed.
Lemma read_out t ps k : read ps k (out t) = Some (view t).
Proof. apply emit_read; [intro; reflexivity|apply scoped]. Qed.
Lemma supported t env : core_supported env (out t) = true.
Proof. exact (read_supported (read_out t [] 0) env). Qed.
Lemma grow t : 1 <= budget t.
Proof. induction t; cbn [budget]; lia. Qed.

Section Reduction.
Context (env:environment) (ps:list name) (g:Syntax.context).

(** Unconditional erasure even for arbitrary executable arguments.
    No typing, termination or support hypothesis is used in this core law. *)
Lemma project i a b x y xs n :
  core (S n) env ps g (core_apps (emit bottom (proj i a b)) (x::y::xs)) =
  core n env ps g (core_apps (pick i x y) xs).
Proof.
  change (emit bottom (proj i a b)) with
    (ELam NameAnon BDefault (T a) (ELam NameAnon BDefault (T b) (EBVar (pick i 1 0)))).
  rewrite apply_batch. destruct i,xs; reflexivity.
Qed.

Lemma strip t : forall xs n,
  core n env ps g (core_apps (out t) xs) =
  if steps t <=? n
  then core (n - steps t) env ps g (core_apps (iden (tip t)) xs)
  else Decline OutOfFuel.
Proof.
  induction t as [a|f l x r|i a b x l y r]; intros xs n.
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
  - change (core_apps (out (branch i a b x y)) xs)
      with (core_apps (emit bottom (proj i a b)) (out x::out y::xs)).
    destruct n as [|n]; [reflexivity|]. rewrite project.
    destruct i; [apply l|apply r].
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

Lemma project_type i a b :
  VHasType E U G (labelled B (proj i a b)) (A (arr a (arr b (pick i a b)))).
Proof.
  change (VHasType E U G (VLam (A a) (VLam (A b) (VBVar (pick i 1 0))))
     (VForallE (A a) (vlift (A (arr b (pick i a b)))))).
  unfold vlift. rewrite stationary.
  refine (VHasType_lam (formed U G a wf) (VHasType_lam (formed U _ b wf) _)).
  destruct i.
  - pose proof (@VDF_bvar E U _ _ _ (VLookupSucc (A b) (VLookupZero (A a) G))) as h.
    unfold vlift in h. rewrite stationary in h. exact h.
  - exact (@VDF_bvar E U _ _ _ (VLookupZero (A b) (A a::G))).
Qed.

Lemma join_type f x a b c :
  VHasType E U G f (A (arr a b)) -> VHasType E U G x (A (target c)) ->
  match_type a c = true -> VHasType E U G (VApp f x) (A b).
Proof.
  intros u v w. apply shape_exact in w.
  change (VHasType E U G f (VForallE (A a) (vlift (A b)))) in u.
  rewrite w in u. pose proof (VHasType_app u v) as h. now rewrite vinst0_vlift in h.
Qed.

Lemma pick_type i a b x y :
  fits a b x y = true ->
  A (pick i a b) = A (target (pick i (tip x) (tip y))).
Proof.
  unfold fits. rewrite andb_true_iff. intros [l r].
  destruct i; apply shape_exact; assumption.
Qed.

Theorem typed t : good t = true -> VHasType E U G (view t) (A (target (tip t))).
Proof.
  induction t as [a|f l x r|i a b x l y r].
  - intro. apply atom_type; assumption.
  - cbn [good tip]. rewrite !andb_true_iff. intros [[u v] w].
    pose proof (join_type (l u) (r v) w) as h.
    apply shape_exact in w. rewrite w in h. exact h.
  - cbn [good tip]. rewrite !andb_true_iff. intros [[u v] w].
    rewrite <- (pick_type i w).
    unfold fits in w. apply andb_true_iff in w as [p q].
    exact (join_type (join_type (project_type i a b) (l u) p) (r v) q).
Qed.

Theorem same_result t : good t = true ->
  VIsDefEq E U G (view t) (fn (tip t)) (A (target (tip t))).
Proof.
  intro h. exact (VDF_proofIrrel (formed U G (target (tip t)) wf) (typed h)
    (@atom_type E U G wf (tip t))).
Qed.

Context (inj:DefEqInjectivity E) (valid:VCtxWF E U G).

Lemma domain f x a b c :
  VExprWF E U G (VApp f x) -> VHasType E U G f (A (arr a b)) ->
  VHasType E U G x (A (target c)) -> match_type a c = true.
Proof.
  intros [C h] tf tx. destruct (VHasType_app_inv wf valid h) as [D [R [u v]]].
  destruct (VIsDefEqU_forallE_inv wf inj valid
    (VIsDefEq_uniqU wf inj valid u tf)) as [[k dom] _].
  apply shape_exact.
  exact (@syntactic E U wf inj a (target c) G valid
    (VIsDefEq_uniqU wf inj valid (VDF_defeqDF dom v) tx)).
Qed.

Theorem exact_type t : VExprWF E U G (view t) <-> good t = true.
Proof.
  split; [|intro h; eexists; apply typed; assumption].
  induction t as [a|f l x r|i a b x l y r]; [reflexivity| |].
  - intros [C h]. change (VHasType E U G (VApp (view f) (view x)) C) in h.
    destruct (VHasType_app_inv wf valid h) as [D [R [u v]]].
    specialize (l (ex_intro _ _ u)). specialize (r (ex_intro _ _ v)).
    cbn [good]. rewrite l,r. exact (domain (ex_intro _ _ h) (typed l) (typed r)).
  - intros [C h]. change (VHasType E U G
      (VApp (VApp (labelled B (proj i a b)) (view x)) (view y)) C) in h.
    destruct (VHasType_app_inv wf valid h) as [D [R [u v]]].
    destruct (VHasType_app_inv wf valid u) as [D' [R' [_ z]]].
    specialize (l (ex_intro _ _ z)). specialize (r (ex_intro _ _ v)).
    pose proof (domain (ex_intro _ _ u) (project_type i a b) (typed l)) as p.
    pose proof (join_type (project_type i a b) (typed l) p) as w.
    pose proof (domain (ex_intro _ _ h) w (typed r)) as q.
    cbn [good]. unfold fits. now rewrite l,r,p,q.
Qed.
End Declarative.

Print Assumptions pick.
Print Assumptions proj.
Print Assumptions term_ind.
Print Assumptions source.
Print Assumptions out.
Print Assumptions view.
Print Assumptions tip.
Print Assumptions steps.
Print Assumptions fits.
Print Assumptions good.
Print Assumptions price.
Print Assumptions budget.
Print Assumptions scoped.
Print Assumptions read_out.
Print Assumptions supported.
Print Assumptions grow.
Print Assumptions project.
Print Assumptions strip.
Print Assumptions reduction.
Print Assumptions project_type.
Print Assumptions join_type.
Print Assumptions pick_type.
Print Assumptions typed.
Print Assumptions same_result.
Print Assumptions domain.
Print Assumptions exact_type.
