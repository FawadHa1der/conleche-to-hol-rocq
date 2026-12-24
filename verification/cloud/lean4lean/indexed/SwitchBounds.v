(** For a fixed number of chosen gates and erased contractions,
    which least public fuels are possible? *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Scope WeakHead LabelledProgram CallReader
  ArrowReader ArrowMachine BodyChecks NestedCore JointPatterns JointNormal
  SwitchKey SwitchTree SwitchImage SwitchSteps.
From Joint Require Reduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition low h n :=
  match h with 0 => match n with 0 => 1 | _ => 2 end | _ => 2*h+3 end.
Definition high h n :=
  match h with 0 => n+2 | _ => 2*h+Nat.max 3 (n+2) end.

Lemma one_tick ps d p q g t n v y :
  slots g d -> reads ps d p q -> Arrows.scoped d t ->
  ticks (S n) (forget t) v ->
  whnf 1 ds ps g (emit p t) <> Accept y.
Proof.
  intros loc rd sc work.
  assert (pg : program g (emit p t)) by (exists d,p,t;auto).
  rewrite (public_core ps 1 pg (read_supported (emit_read rd sc) ds)).
  destruct (classify_core pg) as [[q0 _]|(z & z' & a & b & step)].
  - destruct (@ticks_count p _ _ _ work t eq_refl) as (u & _ & path).
    inversion path;subst. exfalso. eapply quiet_normal;eassumption.
  - rewrite step. discriminate.
Qed.

Section Execution.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  {a:menu} (loc:slots g d) (rd:reads ps d p q) (sc:well d a).

Theorem bounds n v f y :
  ticks n (forget (chosen a)) v -> (forall z, ~ wh_step v z) ->
  (forall k, whnf k ds ps g (code p a) = timed f k y) ->
  low (height a) n <= f <= high (height a) n.
Proof.
  intros path nf cost.
  assert (at_f : whnf f ds ps g (code p a) = Accept y)
    by (rewrite cost;unfold timed;now rewrite Nat.leb_refl).
  pose proof (@SwitchTree.public ps g d p q a loc rd sc) as pub.
  rewrite pub in at_f. split.
  - destruct (height a) as [|h].
    + cbn [low guard] in *. rewrite Nat.sub_0_r in at_f.
      destruct f as [|[|f]];[discriminate| |destruct n;lia].
      destruct n;[lia|exfalso;exact (one_tick loc rd (scope sc) path at_f)].
    + unfold guard in at_f. destruct (Nat.leb_spec (2*S h+3) f);[assumption|discriminate].
  - destruct (budget ds loc (scope sc) rd path nf) as [u [_ upper]].
    set (cap:=high (height a) n).
    assert (yes : guard (height a) cap = true)
      by (unfold cap;destruct (height a);[reflexivity|apply Nat.leb_le;cbn [high];lia]).
    specialize (cost cap). rewrite pub,yes,upper in cost.
    + unfold timed in cost. destruct (Nat.leb_spec f cap);[assumption|discriminate].
    + unfold cap. destruct (height a);cbn [high];lia.
Qed.

Theorem active_bounds n f y X Y E U G :
  read ps d (code p a) = Some X ->
  steps ds (4*height a+n) X Y -> VWHNF E U (rules ds) G Y ->
  (forall k, whnf k ds ps g (code p a) = timed f k y) ->
  low (height a) n <= f <= high (height a) n.
Proof.
  intros r run normal cost.
  destruct (proj1 (lengths E U G _ rd sc r) (ex_intro _ Y (conj run normal)))
    as (m & u & eq & path & nf).
  replace n with m by lia. exact (bounds path nf cost).
Qed.
End Execution.


Definition slot := push_binding empty_context (ESort LZero) None.
Lemma local : slots slot 1.
Proof. intros [|i] lt;[exists (ESort LZero);reflexivity|lia]. Qed.
Definition assignment (_:nat) := VSort VLZero.
Lemma rd : reads [] 1 Batched.leaves assignment.
Proof. intro;reflexivity. Qed.

Definition realization n f :=
  exists t v y, Arrows.scoped 1 t /\ ticks n (forget t) v /\
    (forall z, ~ wh_step v z) /\
    forall k, whnf k ds [] slot (emit Batched.leaves t) = timed f k y.

Lemma positive n : realization (S n) 2.
Proof.
  set (t := Arrows.label (fun _ : unit => leaf 0) (Batched.source (S n))).
  exists t,Reduction.identity,(Batched.code Reduction.identity). split.
  - apply scoped_label. pose proof (Batched.all_scoped (S n)) as h.
    generalize h. generalize (Batched.source (S n)). generalize 0.
    intros k u. revert k. induction u;intros k sc;cbn in *;try lia;firstorder.
  - split;[unfold t,forget;rewrite roundtrip;apply Batched.cost|].
    split;[intros z s;inversion s|]. intro k. exact (Batched.compressed ds [] slot n k).
Qed.

Lemma extra n f : realization n f -> realization (S n) (S f).
Proof.
  intros (t & v & y & sc & path & nf & time).
  set (s := app (Arrows.lam (leaf 0) (var 0)) t).
  assert (ok : Arrows.scoped 1 s) by exact (conj (Nat.lt_0_succ _) sc).
  exists s,v,y. split;[exact ok|].
  split;[exact (ticks_more (wh_beta (var 0) (forget t)) path)|]. split;[assumption|].
  assert (pg : forall u, Arrows.scoped 1 u -> program slot (emit Batched.leaves u))
    by (intros u good;exists 1,Batched.leaves,u;auto using local).
  intros [|k];[reflexivity|].
  rewrite (public_core [] _ (pg s ok) (read_supported (emit_read rd ok) ds)).
  etransitivity;[exact (apply_batch ds [] slot NameAnon BDefault (ESort LZero)
    (EBVar 0) (emit Batched.leaves t) [] k)|].
  specialize (time k). rewrite (public_core [] _ (pg t sc) (read_supported (emit_read rd sc) ds)) in time.
  exact time.
Qed.

Theorem interval n f : low 0 n <= f <= high 0 n -> realization n f.
Proof.
  unfold low,high. revert n. induction f as [|[|f] ih];intros [|n] h;try lia.
  - exists (var (A:=tree) 0),(var 0),(EBVar 0). split;[exact (le_n 1)|].
    split;[constructor|]. split;[intros z r;inversion r|]. intros [|k];reflexivity.
  - assert (eq:S (S f) = 2) by lia. rewrite eq.
    exists neutral,(forget neutral),(emit Batched.leaves neutral).
    exact (conj (chain_scope 0) (conj (chain_ticks 0)
      (conj neutral_normal (sharp ds 0 local rd)))).
  - destruct f.
    + apply positive.
    + apply extra,ih. destruct n;lia.
Qed.

Print Assumptions one_tick.
Print Assumptions bounds.
Print Assumptions active_bounds.
Print Assumptions local.
Print Assumptions rd.
Print Assumptions positive.
Print Assumptions extra.
Print Assumptions interval.
