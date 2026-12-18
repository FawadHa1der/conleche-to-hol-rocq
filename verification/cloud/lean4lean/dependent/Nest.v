(** The type-former fragment with de Bruijn variables. The level of a
    variable is read from the actual context, never from an annotation on
    the occurrence. In particular the codomain of NPi may refer both to
    the new variable and to arbitrarily distant outer binders. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import Syntax.
From Joint Require Import UniverseBridge ProductBoundary Continuation
  ConObserve TaggedTree TaggedKernel.
Import ListNotations.
Unset Implicit Arguments.

Inductive Form :=
| NSort : VLevel -> Form
| NVar : nat -> Form
| NPi : Form -> Form -> Form.

Fixpoint raw (t : Form) : VExpr :=
  match t with
  | NSort u => VSort u
  | NVar i => VBVar i
  | NPi a b => VForallE (raw a) (raw b)
  end.

Fixpoint plain (t : Form) : Expr :=
  match t with
  | NSort u => ESort (con u)
  | NVar i => EBVar i
  | NPi a b => EForall (plain a) (plain b)
  end.

Inductive nWF (U : nat) : list VExpr -> Form -> VLevel -> Prop :=
| wf_sort : forall G u, vlevel_wf U u -> nWF U G (NSort u) (VLSucc u)
| wf_var : forall G i u, vlevel_wf U u -> VLookup G i (VSort u) -> nWF U G (NVar i) u
| wf_pi : forall G a b u v,
    nWF U G a u -> nWF U (raw a :: G) b v ->
    nWF U G (NPi a b) (VLIMax u v).

Fixpoint scope (k : nat) (t : Form) : Prop :=
  match t with
  | NSort _ => True
  | NVar i => i < k
  | NPi a b => scope k a /\ scope (S k) b
  end.

Fixpoint Match (t s : Form) : Prop :=
  match t,s with
  | NSort u, NSort v => vlevel_equiv u v
  | NVar i, NVar j => i = j
  | NPi a b, NPi c d => Match a c /\ Match b d
  | _,_ => False
  end.

Lemma match_self t : Match t t.
Proof.
  induction t; cbn [Match]; [intro; reflexivity|reflexivity|now split].
Qed.

Lemma match_swap t s : Match t s -> Match s t.
Proof.
  revert s. induction t; intros [| |]; cbn [Match]; try tauto.
  - intros H ls. symmetry. apply H.
  - intros H. symmetry. exact H.
  - intros [h1 h2]. split; [now apply IHt1|now apply IHt2].
Qed.

Lemma wf_scope U G t u : nWF U G t u -> scope (length G) t.
Proof.
  induction 1; cbn [scope]; [exact I|eapply VLookup_length_lt; eassumption|].
  split; assumption.
Qed.

Theorem raw_typed L U G t u :
  nWF U G t u -> VHasType L U G (raw t) (VSort u).
Proof.
  induction 1; cbn [raw].
  - now apply VHasType_sort.
  - now apply VHasType_bvar.
  - now apply VHasType_forallE.
Qed.

(** Distinct contexts in the induction allow descent underneath two
    binders with definitionally equal, syntactically different domains.
    The conclusion uses the left context, as in VDF_forallEDF. *)
Theorem match_across L U G H a b u v :
  nWF U G a u -> nWF U H b v -> Match a b ->
  VIsDefEq L U G (raw a) (raw b) (VSort u).
Proof.
  intros ha. revert H b v.
  induction ha as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros H s w hs m; inversion hs; subst; cbn [Match] in m; try contradiction.
  - apply VDF_sortDF; assumption.
  - subst. now apply VDF_bvar.
  - destruct m as [ma mb]. apply VDF_forallEDF.
    + eapply ia; eassumption.
    + eapply ib; eassumption.
Qed.

Theorem match_typed L U G a b u v :
  nWF U G a u -> nWF U G b v -> Match a b ->
  VIsDefEq L U G (raw a) (raw b) (VSort u).
Proof. exact (match_across L U G G a b u v). Qed.

(** For each source binder there are two target binders. The outer
    one records the observed domain and the inner one ranges over Prop.
    These are probe values, independent of inhabitants of the original
    source domain. Marking an atom introduces one additional binder. *)
Fixpoint slot (i : nat) :=
  match i with 0 => 0 | S j => S (S (slot j)) end.

Lemma slot_double i : slot i = 2 * i.
Proof. induction i; cbn [slot]; lia. Qed.

Fixpoint seen (t : Form) : Expr :=
  match t with
  | NSort u => eMark (ESort (con u))
  | NVar i => eMark (EBVar (S (slot i)))
  | NPi a b => eObserve (seen a) (eObserve (ESort LZero) (seen b))
  end.

Fixpoint vseen (t : Form) : VExpr :=
  match t with
  | NSort u => mark (VSort u)
  | NVar i => mark (VBVar (S (slot i)))
  | NPi a b => observe (vseen a) (observe (VSort VLZero) (vseen b))
  end.

Definition ready (k : nat) (H : list VExpr) :=
  forall i, i < k -> VLookup H (slot i) (VSort VLZero).

Lemma ready_more k H A :
  ready k H -> ready (S k) (VSort VLZero :: A :: H).
Proof.
  intros hr [|i] h.
  - exact (@VLookupZero (VSort VLZero) (A :: H)).
  - exact (@VLookupSucc _ _ _ _ (@VLookupSucc A _ _ _ (hr i ltac:(lia)))).
Qed.

Theorem vseen_typed L U G t u :
  nWF U G t u -> forall H, ready (length G) H -> VIsType L U H (vseen t).
Proof.
  induction 1 as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros H hr; cbn [vseen].
  - eexists. eapply observe_typed; [eapply predicates_typed; apply bot_any|].
    apply VHasType_sort. exact wl.
  - eexists. eapply observe_typed; [eapply predicates_typed; apply bot_any|].
    pose proof (hr i (VLookup_length_lt lk)) as lp.
    exact (@VDF_bvar L U (predicates bottom_term :: H) (S (slot i)) (VSort VLZero)
      (@VLookupSucc _ _ _ _ lp)).
  - destruct (ia H hr) as [x hx].
    destruct (ib _ (ready_more _ _ (vseen a) hr)) as [y hy].
    eexists. eapply observe_typed; [exact hx|].
    eapply observe_typed; [apply VHasType_sort; exact I|exact hy].
Qed.

Print Assumptions raw_typed.
Print Assumptions match_across.
Print Assumptions match_typed.
Print Assumptions vseen_typed.
