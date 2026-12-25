(** Direct derivations following ComposeEquation, counting one delta,
    one beta and S k additional identity beta steps per visited row.
    Each delta is certified using the original source, including all
    administrative lambdas. These counts describe these derivations. *)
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

From Joint Require ComposeCert ComposeEquation.
Import ComposeCert (invoke).
From Relay Require Graph GraphCert.
Import GraphCert (decorate, fn).

Lemma subst h a y x :
  vinst0 (decorate h a y) x=decorate h a (vinst0 y x).
Proof.
  induction h as [|h ih];[reflexivity|].
  change (VApp (VLam (vinst0 (A a) x) (VBVar 0)) (vinst0 (decorate h a y) x)=
    VApp (VLam (A a) (VBVar 0)) (decorate h a (vinst0 y x))).
  now rewrite fixed,ih.
Qed.

Section Trace.
Variable k:nat.
Variables (a:Arrows.tree) (gs:graph) (E:VEnv) (G:list Arrows.tree).
Let g:=telescope G.

Inductive shells : nat -> VExpr -> VExpr -> Prop :=
| base x : VHasType E 0 g x (A a) -> shells 0 x x
| peel x n y :
    VIsDefEq E 0 g (VApp (VLam (A a) (VBVar 0)) x) x (A a) ->
    shells n x y -> shells (S n) (VApp (VLam (A a) (VBVar 0)) x) y.

Lemma shell_eq n x y : shells n x y -> VIsDefEq E 0 g x y (A a).
Proof. induction 1;[assumption|now eapply VDF_trans;eassumption]. Qed.

Lemma remove n x : VHasType E 0 g x (A a) ->
  shells n (decorate n a x) x.
Proof.
  intro ty. induction n as [|n ih];[now constructor|].
  pose proof (@GraphCert.variable a E G) as v.
  pose proof (VDF_beta v (VIsDefEq_refl_l (shell_eq ih))) as beta.
  rewrite fixed in beta.
  change (vinst0 (VBVar 0) (decorate n a x)) with (vliftN 0 0 (decorate n a x)) in beta.
  rewrite vliftN_zero in beta. exact (peel beta ih).
Qed.

Inductive trace : nat -> VExpr -> VExpr -> Prop :=
| stop x : VHasType E 0 g x (A a) -> trace 0 x x
| next i w x n y :
    find_decl (index i) (Graph.rows k a gs)=Some (Graph.item k a i w) ->
    VIsDefEq E 0 g (VApp (VConst (index i) []) x) (VApp (fn k a w) x) (A a) ->
    VIsDefEq E 0 g (VApp (fn k a w) x) (decorate (S k) a (invoke w x)) (A a) ->
    shells (S k) (decorate (S k) a (invoke w x)) (invoke w x) ->
    trace n (invoke w x) y ->
    trace (S n) (VApp (VConst (index i) []) x) y.

Lemma equation m x y : trace m x y -> VIsDefEq E 0 g x y (A a).
Proof.
  induction 1 as [x ty|i w x n y hit delta beta wrappers rest ih];[exact ty|].
  exact (VDF_trans delta (VDF_trans beta (VDF_trans (shell_eq wrappers) ih))).
Qed.

Lemma append m x y : trace m x y -> forall n z,trace n y z -> trace (m+n) x z.
Proof.
  induction 1 as [x ty|i w x n y hit delta beta wrappers rest ih];intros r z tail;[exact tail|].
  exact (next hit delta beta wrappers (ih _ _ tail)).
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

Variables (tr:list VDecl) (state:certified (Graph.rows k a gs) tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma unroll i w x m y :
  find_decl (index i) (Graph.rows k a gs)=Some (Graph.item k a i w) ->
  VHasType E 0 g x (A a) ->
  trace m (invoke w x) y ->
  trace (S m) (VApp (VConst (index i) []) x) y.
Proof.
  intros one ty rest.
  pose proof (@SeedDelta.delta _ tr E G (GraphCert.pieces k a gs) state
    (index i) exposed (D a) _ _ one eq_refl (GraphCert.read_value k a w)) as open_fn.
  pose proof (@GraphCert.necessary k a gs tr E state (a::G) w (VBVar 0)
    (@GraphCert.invert (S k) a (a::G) E _ wf
      (proj2 (VHasType_lam_inv wf (BottomWorld.valid wf 0 G) (VIsDefEq_refl_r open_fn))))) as small.
  pose proof (@GraphCert.checked k a gs tr E state (a::G) w _ small (@GraphCert.variable a E G)) as inside.
  unfold D in open_fn. rewrite fork in open_fn.
  pose proof (VDF_appDF open_fn ty) as delta. rewrite BottomWorld.fixed in delta.
  pose proof (VDF_beta (@GraphCert.defined (S k) a (a::G) E _ wf inside) ty) as beta.
  rewrite BottomWorld.fixed,subst,ComposeEquation.subst in beta.
  exact (next one delta beta (remove (S k) (VIsDefEq_refl_l (equation rest))) rest).
Qed.

Lemma prefix xs : valid xs ->
  (forall i w,i<length xs -> find_decl (index i) (Graph.rows k a xs)=Some (Graph.item k a i w) ->
    find_decl (index i) (Graph.rows k a gs)=Some (Graph.item k a i w)) ->
  models (scores xs).
Proof.
  induction xs as [|w xs ih];intros good extend.
  - intros i lt. inversion lt.
  - destruct good as [small good]. specialize (ih good).
    assert (old:models (scores xs)).
    { apply ih. intros i u lt one. apply extend;[cbn;lia|now rewrite Graph.prior by assumption]. }
    intros i lt x ty. rewrite scores_length in lt. cbn [length] in lt.
    cbn [scores].
    destruct (Nat.eq_dec i (length xs)) as [->|earlier].
    + rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia).
      apply (@unroll (length xs) w x (pay (scores xs) w) x).
      * apply extend;[exact lt|]. change ((if name_eqb (index (length xs)) (index (length xs))
          then Some (Graph.item k a (length xs) w) else find_decl (index (length xs)) (Graph.rows k a xs))=
          Some (Graph.item k a (length xs) w)).
        now rewrite name_eqb_refl.
      * exact ty.
      * apply sum;[exact old|now rewrite scores_length|exact ty].
    + rewrite app_nth1 by (rewrite scores_length;lia).
      apply old;[rewrite scores_length;lia|exact ty].
Qed.

Theorem path w x : below (length gs) w -> VHasType E 0 g x (A a) ->
  trace (pay (scores gs) w) (invoke w x) x.
Proof.
  intros bounded ty. apply sum;[|now rewrite scores_length|exact ty].
  apply prefix;[|auto]. apply (proj1 (GraphCert.cert k a gs)). now exists tr,E.
Qed.

Theorem forwards w x : below (length gs) w -> VHasType E 0 g x (A a) ->
  VIsDefEq E 0 g (invoke w x) x (A a).
Proof. intros bounded ty. exact (equation (path bounded ty)). Qed.
End Trace.

Print Assumptions subst.
Print Assumptions shell_eq.
Print Assumptions remove.
Print Assumptions equation.
Print Assumptions append.
Print Assumptions sum.
Print Assumptions unroll.
Print Assumptions prefix.
Print Assumptions path.
Print Assumptions forwards.
