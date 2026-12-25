(** Count paired delta and beta instances in a declarative derivation.
    Each step is tied to a concrete lookup and the read body. This is
    a witness of a specific derivation, not a lower bound on proofs
    of definitional equality, which can also use proof irrelevance. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData ComposeTable.
From Joint Require BottomAdmit BottomHistory SeedAdmit SeedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From Joint Require Import ComposeCert.

From Joint Require Import ComposeEquation.
From Joint Require StreamRead SpineInfer.

Section Trace.
Variables (a:Arrows.tree) (env:environment) (E:VEnv) (G:list Arrows.tree).
Let g:=telescope G.

Inductive trace : nat -> VExpr -> VExpr -> Prop :=
| stop x : VHasType E 0 g x (A a) -> trace 0 x x
| next i w x n y :
    find_decl (index i) env=Some (node a i w) ->
    VIsDefEq E 0 g (VApp (VConst (index i) []) x) (VApp (fn a w) x) (A a) ->
    VIsDefEq E 0 g (VApp (fn a w) x) (invoke w x) (A a) ->
    trace n (invoke w x) y ->
    trace (S n) (VApp (VConst (index i) []) x) y.

Lemma equation m x y : trace m x y -> VIsDefEq E 0 g x y (A a).
Proof.
  induction 1 as [x ty|i w x n y hit delta beta rest ih];[exact ty|].
  exact (VDF_trans delta (VDF_trans beta ih)).
Qed.

Lemma append m x y : trace m x y -> forall n z,trace n y z -> trace (m+n) x z.
Proof.
  induction 1 as [x ty|i w x n y hit delta beta rest ih];intros k z tail;[exact tail|].
  exact (next hit delta beta (ih _ _ tail)).
Qed.

Definition models (ds:list nat) :=
  forall i, i<length ds -> forall x,VHasType E 0 g x (A a) ->
    trace (nth i ds 0) (VApp (VConst (index i) []) x) x.

Lemma sum ds w x : models ds -> below (length ds) w ->
  VHasType E 0 g x (A a) -> trace (pay ds w) (invoke w x) x.
Proof.
  intros ok bounded ty. induction bounded as [|i w lt _ ih];[now apply stop|].
  exact (append (ok i lt _ (VIsDefEq_refl_l (equation ih))) ih).
Qed.

Variables (parts:chunks env) (tr:list VDecl) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma checked xs w : StreamRead.visible a env xs -> below (length xs) w ->
  VHasType E 0 (telescope (a::G)) (invoke w (VBVar 0)) (A a).
Proof.
  intros see bounded. induction bounded as [|i w lt _ ih];[apply variable|].
  destruct (@ComposeTable.lookup a xs i lt) as [v hit].
  pose proof (@SeedDelta.constant _ tr E (a::G) state (index i) exposed (D a) _ (see i v lt hit)) as head.
  unfold D in head. rewrite fork in head.
  pose proof (VHasType_app head ih) as app. now rewrite fixed in app.
Qed.

Lemma unroll i w x m y :
  VHasType E 0 (telescope (a::G)) (invoke w (VBVar 0)) (A a) ->
  find_decl (index i) env=Some (node a i w) ->
  VHasType E 0 g x (A a) ->
  trace m (invoke w x) y ->
  trace (S m) (VApp (VConst (index i) []) x) y.
Proof.
  intros inside one ty rest.
  pose proof (@SeedDelta.delta _ tr E G parts state
    (index i) exposed (D a) _ _ one eq_refl (read_value a w)) as open_fn.
  unfold D in open_fn. rewrite fork in open_fn.
  pose proof (VDF_appDF open_fn ty) as delta. rewrite BottomWorld.fixed in delta.
  pose proof (VDF_beta inside ty) as beta. rewrite BottomWorld.fixed,subst in beta.
  exact (next one delta beta rest).
Qed.

Lemma prefix xs : valid xs ->
  (forall i w,i<length xs -> find_decl (index i) (table a xs)=Some (node a i w) ->
    find_decl (index i) env=Some (node a i w)) ->
  models (scores xs).
Proof.
  induction xs as [|w xs ih];intros good extend.
  - intros i lt. inversion lt.
  - destruct good as [small good]. specialize (ih good).
    assert (old:models (scores xs)).
    { apply ih. intros i u lt one. apply extend;[cbn;lia|now rewrite prior by assumption]. }
    intros i lt x ty. rewrite scores_length in lt. cbn [length] in lt.
    cbn [scores].
    destruct (Nat.eq_dec i (length xs)) as [->|earlier].
    + rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia).
      apply (@unroll (length xs) w x (pay (scores xs) w) x).
      * apply (@checked xs w);[|assumption]. intros j u hl mem.
        apply extend;[cbn;lia|now rewrite prior by assumption].
      * apply extend;[exact lt|]. change ((if name_eqb (index (length xs)) (index (length xs))
          then Some (node a (length xs) w) else find_decl (index (length xs)) (table a xs))=
          Some (node a (length xs) w)).
        now rewrite name_eqb_refl.
      * exact ty.
      * apply sum;[exact old|now rewrite scores_length|exact ty].
    + rewrite app_nth1 by (rewrite scores_length;lia).
      apply old;[rewrite scores_length;lia|exact ty].
Qed.

Variables (gs:graph) (n:nat).
Hypothesis parse:StreamRead.accept a env n=Some gs.
Theorem path w x : below (length gs) w -> VHasType E 0 g x (A a) ->
  trace (pay (scores gs) w) (invoke w x) x.
Proof.
  intros bounded ty. apply sum;[|now rewrite scores_length|exact ty].
  destruct (proj1 (@StreamRead.slice a env n gs) parse) as (_ & ok & see).
  now apply prefix.
Qed.

Theorem forwards w x : below (length gs) w -> VHasType E 0 g x (A a) ->
  VIsDefEq E 0 g (invoke w x) x (A a).
Proof. intros bounded ty. exact (equation (path bounded ty)). Qed.
End Trace.


Lemma found a env n gs w : StreamRead.accept a env n=Some gs -> below (length gs) w ->
    Forall (SpineInfer.found env) (edges a w).
Proof.
  intros hit bounded. destruct (proj1 (@StreamRead.slice a env n gs) hit) as (_ & ok & see).
  unfold edges. induction bounded as [|j u lt _ ih];constructor;[|exact ih].
  destruct (@ComposeTable.lookup a gs j lt) as [v get]. exists exposed,(value a v).
  exact (see j v lt get).
Qed.

Print Assumptions equation.
Print Assumptions append.
Print Assumptions sum.
Print Assumptions checked.
Print Assumptions unroll.
Print Assumptions prefix.
Print Assumptions path.
Print Assumptions forwards.
Print Assumptions found.
