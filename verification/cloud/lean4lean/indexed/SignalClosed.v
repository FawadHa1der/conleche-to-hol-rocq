(** A common addition of recursors still cannot see the formula
    using any judgment with zero free universe parameters. Contexts
    and constants, including the recursors themselves, are allowed. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import CollapseExact Numerical LimitDecl LimitDependent
  MultiDecl FlexDecl SharedDecl SharedGraph SharedSearch SharedSpectrum
  SharedContext SharedCNF Signal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition includes (rs ss:list entry) :=
  forall n v, In (n,v) rs -> exists w, In (n,w) ss.

Lemma arity_inclusion J K rs ss : valid J K rs -> valid J K ss -> includes rs ss ->
  forall n c, venv_constants (world J K rs) n = Some c ->
    exists a, venv_constants (world J K ss) n = Some a /\ vc_uvars a = vc_uvars c.
Proof.
  intros r s h n c found.
  destruct (SharedGraph.lookup r found)
    as [[-> ->]|[[-> ->]|[[-> ->]|[v [p ->]]]]].
  - exact (ex_intro _ _ (conj (knowsB (base s)) eq_refl)).
  - exact (ex_intro _ _ (conj (knowsL (base s)) eq_refl)).
  - exact (ex_intro _ _ (conj (knowsR (base s)) eq_refl)).
  - destruct (h _ _ p) as [w q]. exact (ex_intro _ _ (conj (known s q) eq_refl)).
Qed.

Lemma transfer J K rs ss : valid J K rs -> valid J K ss -> includes rs ss ->
  forall U e i, Legal (world J K rs) U i e -> Legal (world J K ss) U i e.
Proof.
  intros r s h U e. induction e; intros i0 l0; cbn [Legal] in *; try assumption;
    try solve [destruct l0 as [a b];split;auto].
  destruct l0 as [c [found [w len]]].
  destruct (arity_inclusion r s h found) as [a [p q]].
  exists a. rewrite q. auto.
Qed.

Definition indistinguishable E F :=
  forall G, (VCtxWF E 0 G <-> VCtxWF F 0 G) /\
    (VCtxWF E 0 G -> forall x y T, VIsDefEq E 0 G x y T <-> VIsDefEq F 0 G x y T).

Theorem indistinct J K rs ss :
  valid J K rs -> valid J K ss -> includes rs ss -> includes ss rs ->
  numerical (world J K rs) -> numerical (world J K ss) ->
  indistinguishable (world J K rs) (world J K ss).
Proof.
  intros r s h k u v G.
  assert (l : forall i e, Legal (world J K rs) 0 i e <-> Legal (world J K ss) 0 i e).
  { intros. split;[apply (transfer r s h)|apply (transfer s r k)]. }
  assert (g : VCtxWF (world J K rs) 0 G <-> VCtxWF (world J K ss) 0 G).
  { rewrite (numerical_context _ (VEnvDeclsWF_to_VEnvWF (trace r)) u),
      (numerical_context _ (VEnvDeclsWF_to_VEnvWF (trace s)) v).
    induction G; [reflexivity|]. cbn [numerical_ctx]. now rewrite IHG,l. }
  split;[exact g|]. intros ctx x y T.
  rewrite (u _ _ _ _ ctx),(v _ _ _ _ (proj1 g ctx)),!l. reflexivity.
Qed.

Lemma relay_ext d f L ts :
  keeps (rank d) L (rules d f) -> valid L (width_of d) (ts ++ rules d f) ->
  numerical (world L (width_of d) (ts ++ rules d f)).
Proof.
  intros keep ok. rewrite (numerical_iff ok),(all_spec ok). intro b.
  unfold crosses. apply (added ts _ keep). right. apply relay.
Qed.

Lemma same_names d f g ts : includes (ts ++ rules d f) (ts ++ rules d g).
Proof.
  intros n v m. apply in_app_iff in m as [m|[e|[]]].
  - exists v. apply in_app_iff. auto.
  - injection e as <- <-. exists (high d g). apply in_app_iff. right. now left.
Qed.

Theorem closed_contextual d f g L ts :
  keeps (rank d) L (rules d f) -> keeps (rank d) L (rules d g) ->
  valid L (width_of d) (ts ++ rules d f) -> valid L (width_of d) (ts ++ rules d g) ->
  indistinguishable (world L (width_of d) (ts ++ rules d f))
    (world L (width_of d) (ts ++ rules d g)).
Proof.
  intros i j r s. exact (indistinct r s (@same_names d f g ts) (@same_names d g f ts)
    (@relay_ext d f L ts i r) (@relay_ext d g L ts j s)).
Qed.

Theorem closed_exact d f g : scoped d f -> scoped d g ->
  indistinguishable (model d f) (model d g).
Proof.
  intros i j. exact (@closed_contextual d f g (rank d) [] (fun _ _ _ => eq_refl)
    (fun _ _ _ => eq_refl) (valid_model i) (valid_model j)).
Qed.

Print Assumptions arity_inclusion.
Print Assumptions transfer.
Print Assumptions indistinct.
Print Assumptions relay_ext.
Print Assumptions same_names.
Print Assumptions closed_contextual.
Print Assumptions closed_exact.
