(** Exact correspondence from the reading of the wrapped term.
    LeanPort's VWHRed counts the contractions inside a delayed major
    separately. The public checker shares recursive depth instead. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence Inductive.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader
  ArrowReader ArrowMachine Singleton Prefix StratChain IndexedDecl
  IotaRun IotaRunCost IotaRunImage IotaRunTyped WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint overhead ns :=
  match ns with [] => 0 | n::rest => n + 3 + overhead rest end.

Lemma delay_path n :
  steps n (delayed n) (cons [] strat_bottom).
Proof.
  induction n; [constructor|].
  cbn [delayed]. refine (then_step (beta _ _ _) _).
  cbn. rewrite vliftN_zero. exact IHn.
Qed.

Lemma through n f g x : steps n f g -> steps n (VApp f x) (VApp g x).
Proof.
  induction 1; [constructor|]. exact (then_step (fn _ H) IHsteps).
Qed.

Lemma force n f g us M m i : steps n f g ->
  steps n (VApp (partial us M m i) f) (VApp (partial us M m i) g).
Proof.
  induction 1; [constructor|]. exact (then_step (demand _ _ _ _ H) IHsteps).
Qed.

Lemma layer_path n x : steps (n+3) (VApp (launch n) x) x.
Proof.
  refine (compose (through x (force [VLZero] Mot Min strat_bottom (delay_path n))) _).
  refine (then_step (fn x (iota _ _ _ _ _ _)) _).
  refine (then_step (fn x (beta _ _ _)) _).
  cbn. refine (then_step (beta _ _ _) _).
  cbn. rewrite vliftN_zero. constructor.
Qed.

Theorem stack_path ns x : steps (overhead ns) (launch_all ns x) x.
Proof.
  induction ns as [|n ns ih]; [constructor|]. exact (compose (layer_path n _) ih).
Qed.

Theorem normal_factor E U G ns x y k : VWHNF E U pat G y ->
  (steps k (launch_all ns x) y <->
    exists l, k = overhead ns+l /\ steps l x y).
Proof.
  intro nf. split.
  - intro first. exact (residual (stack_path ns x) first nf).
  - intros [l [-> tail]]. exact (compose (stack_path ns x) tail).
Qed.

Theorem remove_stack E U G ns x y :
  VWHRedS E U pat G (launch_all ns x) y /\ VWHNF E U pat G y <->
  VWHRedS E U pat G x y /\ VWHNF E U pat G y.
Proof.
  rewrite !path. split.
  - intros [[k h] nf]. destruct (residual (stack_path ns x) h nf) as [l [_ r]].
    split; [now exists l|exact nf].
  - intros [[l r] nf]. split; [exists (overhead ns+l);exact (compose (stack_path ns x) r)|exact nf].
Qed.

(** Every counted path to a normal form consists of the wrapping
    cost and a path of exactly the indicated length in the untyped
    erasure. Conversely every such erased path lifts to that length. *)
Lemma to_ticks n q t z : steps n (labelled q t) z ->
  exists u, z = labelled q u /\ ticks n (forget t) (forget u) /\
    VRTClosure labelled_wh t u /\ forall p, count n (emit p t) (emit p u).
Proof.
  revert t z. induction n as [|n ih];intros t z h;inversion h;subst.
  - exists t. repeat split; [constructor|exact VRTC_rfl|intro; constructor].
  - match goal with
    | a : contract _ ?x, r : steps n ?x _ |- _ =>
      pose proof (proj2 (shape venv_empty 0 [] _ _) a) as step;
      destruct (labelled_reflect (p:=q) step (t:=t) eq_refl) as [v [s <-]];
      destruct (ih v _ r) as (u & -> & y & z' & count')
    end.
    exists u. split; [reflexivity|]. split; [exact (ticks_more (forget_wh s) y)|].
    split; [exact (VRTC_head s z')|]. intro p. exact (more (raw_emit p s) (count' p)).
Qed.

Lemma from_ticks n y z q : ticks n y z ->
  forall t, y = forget t ->
  exists u, z = forget u /\ steps n (labelled q t) (labelled q u).
Proof.
  induction 1 as [y|n x v z h r ih];intros t eq.
  - exists t. split; [assumption|constructor].
  - destruct (forget_reflect h eq) as [j [a e]].
    destruct (ih _ (eq_sym e)) as [u [-> b]].
    exists u. split; [reflexivity|].
    exact (then_step (proj1 (shape venv_empty 0 [] _ _)
      (labelled_forward venv_empty 0 pat [] q a)) b).
Qed.

Theorem lengths E U G k ns q t :
  (exists y, steps k (launch_all ns (labelled q t)) y /\ VWHNF E U pat G y) <->
  exists n u, k = overhead ns + n /\ ticks n (forget t) u /\ forall v, ~ wh_step u v.
Proof.
  split.
  - intros [y [r nf]].
    destruct (proj1 (normal_factor ns _ k nf) r) as [n [eq a]].
    destruct (to_ticks a) as (u & -> & p & _).
    exists n,(forget u). exact (conj eq (conj p (proj2 (labelled_whnf E U pat G q u) nf))).
  - intros (n & u & -> & r & nf).
    destruct (from_ticks q r eq_refl) as [v [-> a]].
    exists (labelled q v). split; [exact (compose (stack_path ns _) a)|].
    now apply labelled_whnf.
Qed.

Section Image.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr}
  {q:nat -> VExpr} {t:tm tree}
  (loc:slots g d) (sc:Arrows.scoped d t) (rd:reads ps d p q).

Theorem projection env ns E U G X Y :
  read ps d (stack ns (emit p t)) = Some X ->
  ((exists f z, whnf f (installed env) ps g (stack ns (emit p t)) = Accept z /\
    read ps d z = Some Y) <->
   VWHRedS E U pat G X Y /\ VWHNF E U pat G Y).
Proof.
  rewrite (read_stack ns (emit_read rd sc)). intros [= <-].
  rewrite remove_stack. exact (stack_projection env ns E U pat G Y loc sc rd).
Qed.

Theorem admitted fuel env recs out ns E U G :
  admit_inductive fuel env [family Direct] [constructor_at Direct] recs = Accept out ->
  exists X, read ps d (stack ns (emit p t)) = Some X /\
    forall Y, (exists f z, whnf f out ps g (stack ns (emit p t)) = Accept z /\
      read ps d z = Some Y) <->
    VWHRedS E U pat G X Y /\ VWHNF E U pat G Y.
Proof.
  intro ok. apply Prefix.transport in ok as [_ [_ ->]].
  pose proof (read_stack ns (emit_read rd sc)) as r.
  eexists. split; [exact r|]. intro Y. exact (projection env E U G Y r).
Qed.

Lemma enough ns n f : cost ns n <= f ->
  cost ns 0 <= f /\ n <= f - 3 * length ns.
Proof.
  revert f. induction ns as [|j ns ih];cbn [cost length];intros f bound;[lia|].
  destruct (ih (f-3) ltac:(lia)) as [a b]. lia.
Qed.

Theorem public_bound env ns E U G k Y :
  steps k (launch_all ns (labelled q t)) Y -> VWHNF E U pat G Y ->
  exists n z, k = overhead ns + n /\ read ps d z = Some Y /\
    forall f, cost ns (n+2) <= f ->
      whnf f (installed env) ps g (stack ns (emit p t)) = Accept z.
Proof.
  intros r nf. destruct (residual (stack_path ns _) r nf) as [n [eq tail]].
  destruct (to_ticks tail) as (u & -> & _ & path_u & exact_steps).
  exists n,(emit p u). split; [exact eq|]. split; [exact (emit_read rd (label_scope_steps sc path_u))|].
  intros f h. destruct (enough h) as [lo hi].
  assert (code : program g (emit p t)) by (exists d,p,t;auto).
  pose proof (read_supported (emit_read rd sc) (installed env)) as ok.
  rewrite (public_stack ps ns f code ok), (proj2 (Nat.leb_le _ _) lo), (public_core ps _ code ok).
  apply (core_complete _ _ code (exact_steps p)); [|exact hi].
  apply raw_normal. exact (proj2 (labelled_whnf E U pat G q u) nf).
Qed.
End Image.

Print Assumptions delay_path.
Print Assumptions through.
Print Assumptions force.
Print Assumptions layer_path.
Print Assumptions stack_path.
Print Assumptions normal_factor.
Print Assumptions remove_stack.
Print Assumptions to_ticks.
Print Assumptions from_ticks.
Print Assumptions lengths.
Print Assumptions projection.
Print Assumptions admitted.
Print Assumptions enough.
Print Assumptions public_bound.
