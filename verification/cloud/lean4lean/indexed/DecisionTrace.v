(** A run records the least public fuel, public syntax, and the
    repaired syntax read at the active endpoint. The two expressions
    differ only when a guard normalizes and misses both constructors. *)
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
From Joint Require Import ReadSubBeta JointPatterns JointNormal JointRest
  JointRoute JointPublic DecisionTree.

From Joint Require Import DecisionActive.

Lemma cold ps d b xs : forall X,
  read ps d (core_apps (TwinStep.ctor b one) xs) = Some X -> still ds X.
Proof.
  assert (more : forall ys e H, read ps d e = Some H ->
    still ds H -> room ds H (length ys) ->
    forall Y, read ps d (core_apps e ys) = Some Y -> still ds Y).
  { induction ys as [|a ys ih];intros e H rh nf ok Y ry.
    - change (read ps d e = Some Y) in ry. rewrite rh in ry. now injection ry as <-.
    - destruct (@NestedActive.read_prefix ps d ys (EApp e a) Y ry) as [W rw].
      cbn [read] in rw. rewrite rh in rw. destruct (read ps d a) as [A|] eqn:ra;[|discriminate].
      destruct (next A nf ok) as [n t]. apply (ih (EApp e a) (VApp H A));try assumption.
      cbn [read]. now rewrite rh,ra. }
  apply (more xs _ (atom b [VLSucc VLZero])).
  - destruct b;reflexivity.
  - apply JointNormal.chosen,twin.
  - destruct b; (split;[discriminate|split;discriminate]).
Qed.

Lemma stopped ps d p t X :
  read ps d (test p t) = Some X -> (forall z, ~wh_step (forget t) z) -> still ds X.
Proof.
  intros rx normal. pose proof (proj2 (test_normal p t) normal) as nf.
  destruct (head p t []) as [(b & ys & s)|(n & bi & a & h & ys & s)];
    rewrite app_nil_r in s;pose proof (Reopen.spine_rebuild s) as eq.
  - change (core_apps (TwinStep.ctor b one) ys = test p t) in eq.
    rewrite <-eq in rx. exact (@cold ps d b ys X rx).
  - change (core_apps (ELam n bi a h) ys = test p t) in eq.
    rewrite <-eq in nf,rx. destruct ys as [|x xs].
    + change (read ps d (ELam n bi a h) = Some X) in rx.
      cbn [read] in rx. destruct (read ps d a),(read ps (S d) h);try discriminate.
      injection rx as <-. intros z step. inversion step.
    + exfalso. exact (nf _ (raw_spine xs (raw_root n bi a h x))).
Qed.

Section Trace.
Variables (ps:list name) (g:Syntax.context) (p:nat -> expr).
Inductive trace : decision -> nat -> expr -> expr -> Prop :=
| static a n y : (forall f, whnf f ds ps g (code p a) = timed n f y) ->
    trace (bundle a) n y y
| blocked t l r u m : clock p t u m -> answer u = None ->
    trace (ask t l r) (2+m) (compile p (ask t l r)) (compile p (ask u l r))
| selected t l r u b m n y z : clock p t u m -> answer u = Some b ->
    trace (side b l r) n y z -> trace (ask t l r) (2+Nat.max m n) y z.
End Trace.

Section Proofs.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Theorem build a : terminates a -> valid d a -> exists n y z, trace ps g p a n y z.
Proof.
  induction 1 as [a h|t l r u endpt tag|t l r u b endpt tag _ ih];intro ok.
  - destruct (proj2 (@SwitchImage.halts ps g d p q a loc rd ok) h) as [f [y run]].
    destruct (SwitchTree.readable rd ok) as [X rx].
    destruct BodyChecks.checked as (_ & _ & _ & tr & D & _ & state & form & _).
    destruct (@JointPublic.public ds tr D form state (MixedLookup.with_direct state eq_refl)
      ps g d _ X f y loc rx run) as (m & Y & Z & _ & work & _).
    exists m,y,y. exact (static work).
  - destruct (DecisionCost.cost p endpt) as [m work].
    do 3 eexists. exact (@blocked ps g p t l r u m (conj endpt work) tag).
  - destruct (DecisionCost.cost p endpt) as [m work]. destruct ok as [_ [x y]].
    destruct (ih ltac:(destruct b;assumption)) as (n & v & z & next).
    do 3 eexists. exact (@selected ps g p t l r u b m n v z (conj endpt work) tag next).
Qed.
End Proofs.

Section Replay.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Theorem exact_cost a n y z : trace ps g p a n y z -> valid d a ->
  forall f, whnf f ds ps g (compile p a) = timed n f y.
Proof.
  induction 1 as [a n y leaf|t l r u m ck tag|t l r u b m n y z ck tag _ ih];
    intros ok f;[exact (leaf f)| |];rewrite (DecisionTree.public loc rd ok);
    destruct f as [|[|k]];try reflexivity;cbn [compile];rewrite (step_at ck),tag.
  - unfold timed. change (2+m <=? S (S k)) with (m <=? k).
    destruct (m <=? k);reflexivity.
  - destruct ok as [_ [x w]].
    assert (good : valid d (side b l r)) by (destruct b;assumption).
    specialize (ih good k). rewrite (DecisionTree.public loc rd good) in ih.
    cbn [resume]. replace (side b (compile p l) (compile p r)) with (compile p (side b l r))
      by (destruct b;reflexivity).
    rewrite ih. unfold timed. change (2+Nat.max m n <=? S (S k)) with (Nat.max m n <=? k).
    destruct (Nat.leb_spec m k),(Nat.leb_spec n k),(Nat.leb_spec (Nat.max m n) k);try lia;reflexivity.
Qed.
End Replay.

Section Projection.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Theorem projection (E:VEnv) a n y z : trace ps g p a n y z ->
  valid d a -> forall X, read ps d (compile p a) = Some X ->
  exists Y Z, read ps d y = Some Y /\ read ps d z = Some Z /\
    path ds X Y /\ (Y = Z \/ repair ds Y Z) /\ still ds Z.
Proof.
  induction 1 as [a n y leaf|t l r u m ck tag|t l r u b m n y z ck tag _ ih];
    intros ok X rx.
  - specialize (leaf n). unfold timed in leaf. rewrite Nat.leb_refl in leaf.
    destruct BodyChecks.checked as (_ & _ & _ & tr & D & _ & state & form & _).
    destruct (@JointPublic.public ds tr D form state (MixedLookup.with_direct state eq_refl)
      ps g d _ X n y loc rx leaf) as (m & Y & Z & _ & _ & ry & _).
    destruct (proj1 (@SwitchImage.active ps g d p q a loc rd ok E 0 [] X Y rx)
      (ex_intro _ n (ex_intro _ y (conj leaf ry)))) as [run nf].
    exists Y,Y. rewrite ry. repeat split;try now left.
    + exact (proj1 (paths _ _ _ _ _ _) run).
    + exact (proj1 (normal _ _ _ _ _) nf).
  - destruct ok as [_ [vl vr]]. destruct ck as [[steps nf] _].
    destruct (DecisionTree.readable rd vl) as [L rl],(DecisionTree.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [compile] in rx |- *. rewrite (shape rl rr (t:=test p t) rt) in rx |- *. injection rx as <-.
    assert (r0 : VRTClosure raw (test p t) (test p u)) by (rewrite test_image;now exists u).
    destruct (@raw_reads ps d E 0 [] (rules ds) _ _ r0 T rt) as [B [rb h]].
    destruct (prepend (twin_demand [VLSucc VLZero] (literal select) L R (literal (branch_index true)) twin)
      (proj1 (paths _ _ _ _ _ _) h) (stopped rb nf)) as [out fixup].
    + discriminate.
    + intros us M l' r' i c vs _. apply (JointStop.no_atom rb). now rewrite action.
    + rewrite (shape rl rr rb). do 2 eexists. split;[reflexivity|]. split;[reflexivity|].
      exact (conj VRTC_rfl (conj (or_intror fixup) out)).
  - destruct ok as [_ [vl vr]].
    destruct (DecisionTree.readable rd vl) as [L rl],(DecisionTree.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [compile] in rx. rewrite (shape rl rr (t:=test p t) rt) in rx. injection rx as <-.
    destruct (ih ltac:(destruct b;assumption) (side b L R) ltac:(destruct b;assumption))
      as (Y & Z & ry & rz & run & fixup & nf).
    exists Y,Z. split;[exact ry|]. split;[exact rz|]. split;[|now split].
    exact (VRTC_trans (@route E ps d p t u b T L R rt (proj1 ck) tag) run).
Qed.
End Projection.

(** This includes the negative direction at each individual fuel.
    No cost exists for a diverging decision. *)
Theorem value ps g d p q a f y : slots g d -> reads ps d p q -> valid d a ->
  (whnf f ds ps g (compile p a) = Accept y <->
    exists n z, trace ps g p a n y z /\ n <= f).
Proof.
  intros local rd ok. split.
  - intro run.
    pose proof (proj1 (DecisionTree.halts local rd ok) (ex_intro _ f (ex_intro _ y run))) as endpt.
    destruct (build local rd endpt ok) as (n & v & z & t).
    rewrite (exact_cost local rd t ok) in run. unfold timed in run.
    destruct (Nat.leb_spec n f);[|discriminate]. injection run as ->. now exists n,z.
  - intros (n & z & t & le). rewrite (exact_cost local rd t ok).
    unfold timed. now rewrite (proj2 (Nat.leb_le n f) le).
Qed.

Theorem active_value ps g d p q a X Z E U G :
  slots g d -> reads ps d p q -> valid d a -> read ps d (compile p a) = Some X ->
  (VWHRedS E U (rules ds) G X Z /\ VWHNF E U (rules ds) G Z <->
    exists n y z, trace ps g p a n y z /\ read ps d z = Some Z).
Proof.
  intros local rd ok rx. split.
  - intros [r nf].
    pose proof (@DecisionActive.reflect ps g d p q local rd E a ok X Z rx
      (proj1 (paths _ _ _ _ _ _) r) (proj1 (normal _ _ _ _ _) nf)) as endpt.
    destruct (build local rd endpt ok) as (n & y & z & t).
    destruct (projection local rd E t ok rx) as (Y & W & _ & rz & before & after & stop).
    pose proof (unique_end (proj1 (paths _ _ _ _ _ _) r) (proj1 (normal _ _ _ _ _) nf)
      (VRTC_trans before (JointRest.finish after)) stop) as eq.
    subst W. now exists n,y,z.
  - intros (n & y & z & t & rz).
    destruct (projection local rd E t ok rx) as (Y & W & _ & rw & before & after & stop).
    rewrite rw in rz. injection rz as <-. rewrite paths,normal.
    exact (conj (VRTC_trans before (JointRest.finish after)) stop).
Qed.

Print Assumptions cold.
Print Assumptions stopped.
Print Assumptions build.
Print Assumptions exact_cost.
Print Assumptions projection.
Print Assumptions value.
Print Assumptions active_value.
