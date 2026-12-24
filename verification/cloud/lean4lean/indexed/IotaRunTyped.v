(** Independent declarative typing of the iota stack. Its trailing
    argument may be any proof of truth in the current context. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import StratChain StratGeneric CallReader Singleton
  ExecutableIota IndexedDecl IndexedHistory IotaRun IotaRunCost IotaRunImage.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition T := VForallE strat_bottom strat_bottom.
Definition L := VForallE T T.
Definition Mot := VLam prop (VLam (VApp B (VBVar 0)) L).
Definition Min := VLam prop (VLam T (VBVar 0)).
Definition Maj := VApp B strat_bottom.
Fixpoint delayed n :=
  match n with 0 => VApp C strat_bottom
  | S k => VApp (VLam Maj (VBVar 0)) (delayed k) end.
Definition launch n := VApp (VApp (VApp (VApp (VConst nameF [VLZero])
    Mot) Min) strat_bottom) (delayed n).
Fixpoint launch_all ns e :=
  match ns with [] => e | n::rest => VApp (launch n) (launch_all rest e) end.

Lemma read_delay ps d n : read ps d (delay n) = Some (delayed n).
Proof.
  induction n; [reflexivity|]. cbn [delay read]. rewrite IHn. reflexivity.
Qed.

Lemma read_stack ps d ns e x : read ps d e = Some x ->
  read ps d (stack ns e) = Some (launch_all ns x).
Proof.
  intro h. induction ns as [|n ns ih];[exact h|].
  cbn [stack layer frame ExecutableIota.call start argument indexed read]. rewrite ih,read_delay. reflexivity.
Qed.

Section Semantic.
Context {E:VEnv} (U:nat) (base:Base E false)
  (lookup:venv_constants E nameF = Some (fSig false 1 (VLParam 0))).

Lemma truth_type G : VHasType E U G T prop.
Proof.
  exact (@strat_prop_product E U G _ _ _ VLZero I (strat_bottom_typed _ _ _)
    (strat_bottom_typed _ _ _)).
Qed.

Lemma result_type G : VHasType E U G L prop.
Proof. exact (@strat_prop_product E U G _ _ _ VLZero I (truth_type _) (truth_type _)). Qed.

Lemma second G : VHasType E U (prop::G) (VLam (VApp B (VBVar 0)) L)
    (VForallE (VApp B (VBVar 0)) prop).
Proof.
  exact (VHasType_lam (VHasType_app (tb base _) (@VDF_bvar E U _ _ _ (VLookupZero prop G)))
    (result_type _)).
Qed.

Lemma at_sort G x t : VHasType E U G x prop -> VHasType E U G t (VApp B x) ->
  VIsDefEq E U G (VApp (VApp Mot x) t) L prop.
Proof.
  intros p q. pose proof (VDF_beta (second G) p) as a. cbn in a.
  rewrite vliftN_zero in a.
  exact (VDF_trans (VDF_appDF a q) (VDF_beta (result_type _) q)).
Qed.

Lemma major_typed G n : VHasType E U G (delayed n) Maj.
Proof.
  induction n; [exact (tc base (strat_bottom_typed _ _ _))|].
  exact (VHasType_app (VHasType_lam (VHasType_app (tb base _) (strat_bottom_typed _ _ _))
    (@VDF_bvar E U _ _ _ (VLookupZero Maj G))) IHn).
Qed.

Lemma launch_type G n : VHasType E U G (launch n) L.
Proof.
  pose proof (@VHasType_const E U G nameF _ [VLZero] lookup
    (Forall_cons VLZero I (Forall_nil _)) eq_refl) as rec.
  pose proof (VHasType_app rec (VHasType_lam (VHasType_sort E U G VLZero I) (second G))) as first.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop G)) as p.
  pose proof (VDF_defeqDF (VDF_symm (at_sort p (tc base p)))
    (VHasType_lam (truth_type _) (@VDF_bvar E U _ _ _ (VLookupZero T (prop::G))))) as minor_body.
  pose proof (VHasType_app first (VHasType_lam (VHasType_sort E U G VLZero I) minor_body)) as ready.
  pose proof (strat_bottom_typed E U G) as a. pose proof (major_typed G n) as b.
  pose proof (VHasType_app (VHasType_app ready a) b) as term.
  cbn in term. rewrite !vliftN_zero in term. exact (VDF_defeqDF (at_sort a b) term).
Qed.

Theorem stack_eq ns G x : VHasType E U G x T ->
  VIsDefEq E U G (launch_all ns x) x T.
Proof.
  intro h. induction ns as [|n ns ih]; [exact h|].
  exact (VDF_proofIrrel (truth_type _)
    (VHasType_app (launch_type G n) (VIsDefEq_refl_l ih)) h).
Qed.
End Semantic.

From Joint Require Import PureMoreTransport StrengthClosed GenericProgram
  Universal Arrows LabelledProgram ArrowReader ArrowMachine
  SingletonStep SingletonBridge IotaBridge.

Lemma inherited A E : venv_add_induct A (SingletonStep.output Direct) = Some E ->
  Base E false /\ venv_constants E nameF = Some (fSig false 1 (VLParam 0)).
Proof.
  intro add. assert (ord : venv_ordered venv_empty A) by
    (split; cbn; intros; [discriminate|contradiction]).
  destruct (restrict_block ord add) as [Q [a sub]].
  destruct (@IndexedHistory.signature false 1 (VLParam 0) Q a) as [base look].
  split; [constructor|].
  - exact (venv_ord_const sub (knowsB base)).
  - exact (venv_ord_const sub (knowsC base)).
  - exact (venv_ord_const sub look).
Qed.

Theorem admitted_stack fuel env A trace recs ds :
  VEnvDeclsWF trace A -> DefEqInjectivity A -> same_names env A ->
  admit_inductive fuel env [family Direct] [constructor_at Direct] recs = Accept ds ->
  exists E, VEnvDeclsWF (VDInduct (SingletonStep.output Direct)::trace) E /\ sound E /\
    forall ps g ns f,
      whnf f ds ps g (stack ns point) =
        (if cost ns 1 <=? f then Accept point else Decline OutOfFuel) /\
      exists X Y Z, read ps 0 (stack ns point) = Some X /\ read ps 0 point = Some Y /\
        read ps 0 truth = Some Z /\ VIsDefEq E (length ps) [] X Y Z.
Proof.
  intros hist inj names ok.
  destruct (bridge hist inj names ok) as (E & -> & proj & add & next & _ & _ & _ & good).
  destruct (inherited add) as [b q].
  exists E. split;[exact next|]. split;[exact good|]. intros ps g ns f.
  split; [apply (point_cost env)|].
  set (Y:= VLam strat_bottom (VBVar 0)).
  assert (t : VHasType E (length ps) [] Y T)
    by exact (VHasType_lam (strat_bottom_typed _ _ _)
      (@VDF_bvar E (length ps) _ _ _ (VLookupZero strat_bottom []))).
  exists (launch_all ns Y),Y,T. split; [exact (@read_stack ps 0 ns point Y eq_refl)|].
  exact (conj eq_refl (conj eq_refl (stack_eq b q ns t))).
Qed.

(** In a different kind of theory, assume both the recursor signature
    and universal program typing. The wrapped code itself then has
    every requested arrow type. This is not an admission assertion. *)
Theorem labelled_stack E U G n p q t a ps ns :
  VEnvWF E -> identity_test E -> Base E false ->
  venv_constants E nameF = Some (fSig false 1 (VLParam 0)) ->
  VCtxWF E U G -> proof_slots E U G n -> Arrows.scoped n t -> reads ps n p q ->
  (forall i, VHasType E U G (q i) IndexedDecl.prop) ->
  exists X Y Z, read ps n (stack ns (emit p t)) = Some X /\
    read ps n (emit p t) = Some Y /\ read ps n (etch p a) = Some Z /\
    VIsDefEq E U G X Y Z.
Proof.
  intros wf yes base lookup valid loc sc rd leaves.
  pose proof (identity_paths wf yes) as paths.
  pose proof (@labelled_bottom E wf paths U t G n q valid loc sc leaves) as bot.
  pose proof (@truth_type E U G) as tp.
  pose proof (cast_apply (paths U G _ _ valid (strat_bottom_typed E U G) tp) bot) as t0.
  pose proof (stack_eq base lookup ns t0) as eq.
  exists (launch_all ns (labelled q t)),(labelled q t),(read_tree q a).
  exact (conj (read_stack ns (emit_read rd sc)) (conj (emit_read rd sc) (conj (etch_read a rd)
    (cast_apply (paths U G _ _ valid tp (tree_forms a wf leaves)) eq)))).
Qed.

Print Assumptions read_delay.
Print Assumptions read_stack.
Print Assumptions truth_type.
Print Assumptions result_type.
Print Assumptions second.
Print Assumptions at_sort.
Print Assumptions major_typed.
Print Assumptions launch_type.
Print Assumptions stack_eq.
Print Assumptions inherited.
Print Assumptions admitted_stack.
Print Assumptions labelled_stack.
