(** A syntactic consequence of the third selector equation.
    In the indicated constant-free fragment, including arbitrary
    binder annotations, equality at an arbitrary third expression
    reduces exactly to variable scope and level well-formedness. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratChain StratGeneric StratClosed StrengthClosed
  Spectrum Overlap Universal Diagonal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

Fixpoint fragment n (t : VExpr) : Prop :=
  match t with
  | VBVar _ => True
  | VSort u => forall ls, S (S (S (vlevel_eval ls u))) <= n
  | VConst _ _ => False
  | VApp a b | VLam a b | VForallE a b => fragment n a /\ fragment n b
  end.

Definition scoped_at U G t :=
  vclosedN (length (G : list VExpr)) t /\ vlevelWF U t.

Definition prop_vars E U G :=
  forall i, i < length G -> VHasType E U G (VBVar i) prop.

Section Fragment.
Context {E : VEnv} {n : nat} (wf : VEnvWF E) (h : at_number E n) (le : 3 <= n).
Local Definition h1 := @downward E n 1 wf ltac:(lia) h.
Local Definition h3 := @downward E n 3 wf le h.

Lemma sort_prop U G u :
  VCtxWF E U G -> fragment n (VSort u) -> vlevel_wf U u ->
  VHasType E U G (VSort u) prop.
Proof.
  intros wg bound wu. cbn [fragment] in bound.
  pose proof (ceiling_spec u) as s. destruct (ceiling u) as [i|] eqn:c.
  2: { destruct (s n) as [ls big]. specialize (bound ls). lia. }
  specialize (bound []). rewrite s in bound.
  pose proof (@vlevel_wf_mono 0 U _ (Nat.le_0_l U) (strat_numeral_wf i)) as wi.
  assert (ty : VHasType E U G (VSort (VLSucc u)) (VSort (strat_numeral (S (S i))))).
  { refine (VDF_defeqDF (@VDF_sortDF E U G (VLSucc (VLSucc u))
      (strat_numeral (S (S i))) wu wi _) (VHasType_sort E U G (VLSucc u) wu)).
    intro ls. rewrite strat_numeral_eval. cbn. now rewrite s. }
  pose proof (@below_bottom E U G n (S (S i)) _ wf h le bound wg ty) as from.
  exact (prop_cast wf h1 wg (strat_bottom_typed E U G) (prop_self wf h3 wg)
    (cast_apply from (VHasType_sort E U G u wu))).
Qed.

Lemma vars_cons U G A :
  VCtxWF E U G -> prop_vars E U G -> VHasType E U G A prop ->
  prop_vars E U (A :: G).
Proof.
  intros wg vars a [|i] lt.
  - pose proof (strat_cons wg a) as wg'.
    exact (prop_cast wf h1 wg' (VIsDefEq_weak A (VEnvWF_closed wf) a)
      (prop_self wf h3 wg') (@VHasType_bvar E U _ 0 _ (VLookupZero A G))).
  - simpl in lt. exact (VIsDefEq_weak A (VEnvWF_closed wf) (vars i ltac:(lia))).
Qed.

Theorem fragment_prop U t G :
  VCtxWF E U G -> prop_vars E U G -> fragment n t ->
  scoped_at U G t -> VHasType E U G t prop.
Proof.
  revert G. induction t as [i|u|c us|f hf x hx|A ha b hb|A ha b hb];
    intros G wg vars r [sc w].
  - exact (vars i sc).
  - exact (sort_prop wg r w).
  - contradiction.
  - exact (closed_application wf h1 wg (prop_self wf h3 wg)
      (hf _ wg vars (proj1 r) (conj (proj1 sc) (proj1 w)))
      (hx _ wg vars (proj2 r) (conj (proj2 sc) (proj2 w)))).
  - pose proof (ha _ wg vars (proj1 r) (conj (proj1 sc) (proj1 w))) as a.
    pose proof (strat_cons wg a) as wg'.
    pose proof (hb _ wg' (vars_cons wg vars a) (proj2 r)
      (conj (proj2 sc) (proj2 w))) as b'.
    exact (prop_cast wf h1 wg (@strat_prop_product E U G _ _ _ VLZero I a
      (prop_self wf h3 wg')) (prop_self wf h3 wg) (VHasType_lam a b')).
  - pose proof (ha _ wg vars (proj1 r) (conj (proj1 sc) (proj1 w))) as a.
    exact (@strat_prop_product E U G _ _ _ VLZero I a
      (hb _ (strat_cons wg a) (vars_cons wg vars a) (proj2 r)
        (conj (proj2 sc) (proj2 w)))).
Qed.

Theorem fragment_exact U G x y T :
  VCtxWF E U G -> prop_vars E U G ->
  fragment n x -> fragment n y -> fragment n T ->
  (VIsDefEq E U G x y T <->
    scoped_at U G x /\ scoped_at U G y /\ scoped_at U G T).
Proof.
  intros wg vars fx fy ft. split.
  - intro eq. pose proof (VEnvWF_closed wf) as cl.
    destruct (VIsDefEq_closedN cl eq (VCtxWF_closed cl wg)) as [sx [sy st]].
    destruct (VIsDefEq_levelWF eq (VCtxWF_levelWF wf wg)) as [ux [uy ut]].
    repeat split; assumption.
  - intros [sx [sy st]].
    pose proof (fragment_prop wg vars ft st) as t.
    exact (VDF_proofIrrel t
      (prop_cast wf h1 wg (prop_self wf h3 wg) t (fragment_prop wg vars fx sx))
      (prop_cast wf h1 wg (prop_self wf h3 wg) t (fragment_prop wg vars fy sy))).
Qed.

End Fragment.

Print Assumptions sort_prop.
Print Assumptions vars_cons.
Print Assumptions fragment_prop.
Print Assumptions fragment_exact.

(** The context may itself consist entirely of terms in the
    fragment. There is no typing premise for such a telescope. *)
Fixpoint fragment_ctx n U (G : list VExpr) : Prop :=
  match G with
  | [] => True
  | A :: D => fragment_ctx n U D /\ fragment n A /\ scoped_at U D A
  end.

Lemma fragment_context E n U G :
  VEnvWF E -> at_number E n -> 3 <= n -> fragment_ctx n U G ->
  VCtxWF E U G /\ prop_vars E U G.
Proof.
  intros wf h le. induction G as [|A D ih].
  - intros _. split; [exact I|]. intros i hi. inversion hi.
  - intros [d [f sc]]. destruct (ih d) as [wg vars].
    pose proof (fragment_prop wf h le wg vars f sc) as a.
    exact (conj (strat_cons wg a) (vars_cons wf h le wg vars a)).
Qed.

Corollary fragment_iff E n U G x y T :
  VEnvWF E -> at_number E n -> 3 <= n -> fragment_ctx n U G ->
  fragment n x -> fragment n y -> fragment n T ->
  (VIsDefEq E U G x y T <->
    scoped_at U G x /\ scoped_at U G y /\ scoped_at U G T).
Proof.
  intros wf h le ctx.
  destruct (fragment_context wf h le ctx) as [wg vars].
  exact (@fragment_exact E n wf h le U G x y T wg vars).
Qed.

Print Assumptions fragment_context.
Print Assumptions fragment_iff.
