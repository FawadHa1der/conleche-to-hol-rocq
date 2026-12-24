(** Internal nodes run arbitrary labelled terms. A successful guard
    need not return a tag. A miss leaves this call syntactically intact.
    For a hit, the major and branch costs overlap. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ArrowReader ArrowMachine TwinStep TwinCore
  BodyChecks Arrows WeakHead LabelledProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import ExecutableIota NestedCore NestedPlan MixedReflect
  LimitDecl LimitGate TwinTyped SwitchKey SwitchTree SwitchImage ReadSubWhnf DecisionPaint.
From Joint Require Reopen.
From Joint Require Import DecisionCost.

Inductive decision :=
| bundle (a:menu)
| ask (t:tm tree) (l r:decision).
Definition branch z l r := TwinStep.call one select l r (branch_index true) z.
Fixpoint compile (p:nat -> expr) a :=
  match a with
  | bundle m => code p m
  | ask t l r => branch (test p t) (compile p l) (compile p r)
  end.
Fixpoint valid d a :=
  match a with
  | bundle m => well d m
  | ask t l r => Arrows.scoped 2 t /\ valid d l /\ valid d r
  end.
Inductive terminates : decision -> Prop :=
| done m : wh_halts (forget (chosen m)) -> terminates (bundle m)
| miss t l r u : ends t u -> answer u = None -> terminates (ask t l r)
| hit t l r u b : ends t u -> answer u = Some b ->
    terminates (side b l r) -> terminates (ask t l r).

Lemma readable ps d p q a : reads ps d p q -> valid d a ->
  exists X, read ps d (compile p a) = Some X.
Proof.
  intro rd. induction a as [m|t l ih r jh];intro ok;[exact (SwitchTree.readable rd ok)|].
  destruct ok as [_ [x y]]. destruct (ih x) as [L rl],(jh y) as [R rr].
  destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
  cbn [compile branch TwinStep.call read]. unfold test. rewrite rl,rr,rt. eexists;reflexivity.
Qed.

Lemma exposed ps g k p u t :
  whnf_method (checker (S k) ds ps) g t = Accept (test p u) ->
  core_to_constructor (checker (S k) ds ps) (S k) ds g nameB false t = Accept (test p u).
Proof.
  intro eq. unfold core_to_constructor. rewrite eq. cbn [bind].
  destruct u as [i|a h|u1 u2];[destruct i;reflexivity|reflexivity|].
  change (test p (app u1 u2)) with (EApp (test p u1) (test p u2)).
  destruct (fst (core_spine _ _));try reflexivity.
  destruct (core_constructor ds n);reflexivity.
Qed.

Definition resume ps g k z l r choice :=
  match choice with
  | Some b => core k ds ps g (side b l r)
  | None => Accept (branch z l r)
  end.

Definition clock p t u m := ends t u /\ forall ps g k,
  whnf_method (checker (S k) ds ps) g (test p t) = timed m k (test p u).

Lemma step_at p t u m : clock p t u m -> forall ps g k l r,
  core (S (S k)) ds ps g (branch (test p t) l r) =
  if m <=? k then resume ps g k (test p t) l r (answer u) else Decline OutOfFuel.
Proof.
  intros [_ work] ps g k l r. etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl select l r
    (branch_index true) (test p t) [] k)|].
  specialize (work ps g k). unfold timed in work. destruct (m <=? k).
  - rewrite (exposed work). cbn [bind]. rewrite action. destruct (answer u) as [b|];[|reflexivity].
    exact (@arm ds ps g one select l r (branch_index true) (test p t) [] k b).
  - unfold core_to_constructor. rewrite work. reflexivity.
Qed.

Theorem step p t u : ends t u ->
  exists m, forall ps g k l r,
  core (S (S k)) ds ps g (branch (test p t) l r) =
  if m <=? k then resume ps g k (test p t) l r (answer u) else Decline OutOfFuel.
Proof.
  intro path. destruct (DecisionCost.cost p path) as [m work].
  exists m. exact (step_at (conj path work)).
Qed.

Lemma quiet_inert z : quiet z -> inert z.
Proof.
  intros [(n & bi & a & h & ->)|(i & xs & s)].
  - split;reflexivity.
  - split;[destruct z;try reflexivity;destruct z1;try reflexivity;discriminate|].
    intro ps. unfold core_unfold. now rewrite s.
Qed.

Lemma required ps g p t l r k :
  core (S (S k)) ds ps g (branch (test p t) l r) = Decline OutOfFuel \/
  exists u, ends t u.
Proof.
  destruct (demand p t ps g k) as [bad|ok];[|now right].
  left. etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl select l r
    (branch_index true) (test p t) [] k)|].
  unfold core_to_constructor. rewrite bad. reflexivity.
Qed.

Section Outcomes.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Theorem sound a : valid d a -> forall f,
  core f ds ps g (compile p a) = Decline OutOfFuel \/
  exists y, core f ds ps g (compile p a) = Accept y /\ inert y /\ terminates a.
Proof.
  induction a as [a|t l ih r jh];intros ok f.
  - cbn [compile]. rewrite SwitchTree.cost. destruct (guard _ _);[|now left].
    assert (prog : program g (emit p (chosen a))) by (exists d,p,(chosen a);auto using scope).
    destruct (@core_sound ds ps g (f-2*height a) _ prog) as [bad|(y & run & path & endpt)].
    + now left.
    + right. exists y. split;[assumption|]. split;[now apply quiet_inert|]. constructor.
      apply (proj1 (ArrowMachine.halting ds loc (scope ok) rd)). exists (f-2*height a),y.
      now rewrite (public_core ps _ prog (read_supported (emit_read rd (scope ok)) ds)).
  - destruct ok as [_ [x y]]. destruct f as [|[|k]];try (left;reflexivity).
    cbn [compile]. destruct (required ps g p t (compile p l) (compile p r) k)
      as [bad|[u path]];[now left|].
    destruct (step p path) as [m work]. rewrite work. destruct (m <=? k);[|now left].
    destruct (answer u) as [b|] eqn:choice.
    + assert (cont : core k ds ps g (compile p (side b l r)) = Decline OutOfFuel \/
        exists z, core k ds ps g (compile p (side b l r)) = Accept z /\ inert z /\
          terminates (side b l r)) by (destruct b;[apply ih|apply jh];assumption).
      cbn [resume]. replace (side b (compile p l) (compile p r)) with (compile p (side b l r))
        by (destruct b;reflexivity).
      destruct cont as [bad|(z & h & i & j)];[now left|].
      right. exists z. exact (conj h (conj i (@hit t l r u b path choice j))).
    + right. eexists. split;[reflexivity|]. split;[split;reflexivity|exact (@miss t l r u path choice)].
Qed.

Theorem public a : valid d a -> forall f,
  whnf f ds ps g (compile p a) = core f ds ps g (compile p a).
Proof.
  intros ok [|k];[reflexivity|]. destruct (readable rd ok) as [X rx].
  unfold whnf. rewrite (read_supported rx ds). apply finish.
  destruct (sound ok (S k)) as [bad|(y & run & safe & _)];[now left|right;eauto].
Qed.

Theorem complete a : terminates a -> valid d a ->
  exists y m, forall f, m <= f -> core f ds ps g (compile p a) = Accept y.
Proof.
  induction 1 as [a h|t l r u path tag|t l r u b path tag _ ih];intro ok.
  - destruct (proj2 (ArrowMachine.halting ds loc (scope ok) rd) h) as [f [y run]].
    pose proof (read_supported (emit_read rd (scope ok)) ds) as good.
    assert (prog : program g (emit p (chosen a))) by (exists d,p,(chosen a);auto using scope).
    destruct (proj1 (public_result ps y prog good) (ex_intro _ _ run)) as [r nf].
    destruct (ArrowMachine.count_path r) as [n c].
    exists y,(2*height a+n+3). intros j big. cbn [compile]. rewrite SwitchTree.cost.
    assert (yes : guard (height a) j = true)
      by (destruct (height a);[reflexivity|apply Nat.leb_le;lia]).
    rewrite yes. eapply core_complete;[exact prog|exact c|exact nf|lia].
  - destruct (step p path) as [m eq]. exists (compile p (ask t l r)),(S (S m)).
    intros [|[|k]] big;try lia. cbn [compile]. rewrite eq,tag,(proj2 (Nat.leb_le m k) ltac:(lia)).
    reflexivity.
  - destruct (step p path) as [m eq]. destruct ok as [_ [x y]].
    destruct (ih ltac:(destruct b;assumption)) as [z [j go]].
    exists z,(S (S (Nat.max j m))). intros [|[|k]] big;try lia.
    cbn [compile]. rewrite eq,tag,(proj2 (Nat.leb_le m k) ltac:(lia)).
    specialize (go k ltac:(lia)). destruct b;exact go.
Qed.
End Outcomes.

Section Public.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  {a:decision} (loc:slots g d) (rd:reads ps d p q) (ok:valid d a).

Theorem halts : (exists f y, whnf f ds ps g (compile p a) = Accept y) <-> terminates a.
Proof.
  split.
  - intros [f [y run]]. rewrite (public loc rd ok) in run.
    destruct (sound loc rd ok f) as [bad|(z & h & _ & term)];[congruence|exact term].
  - intro h. destruct (complete loc rd h ok) as [z [m eq]].
    exists m,z. rewrite (public loc rd ok). auto.
Qed.

Theorem divergent : ~terminates a <->
  forall f, whnf f ds ps g (compile p a) = Decline OutOfFuel.
Proof.
  split.
  - intros no f. rewrite (public loc rd ok). destruct (sound loc rd ok f)
      as [bad|(z & h & _ & term)];[exact bad|contradiction].
  - intros no h. destruct (proj2 halts h) as [f [z run]]. now rewrite no in run.
Qed.
End Public.

Print Assumptions readable.
Print Assumptions exposed.
Print Assumptions step_at.
Print Assumptions step.
Print Assumptions quiet_inert.
Print Assumptions required.
Print Assumptions sound.
Print Assumptions public.
Print Assumptions complete.
Print Assumptions halts.
Print Assumptions divergent.
