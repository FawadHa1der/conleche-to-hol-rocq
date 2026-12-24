(** Read both selectors at every well-scoped level, including levels
    with several distinct parameters. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive SemanticModel
  UniverseSoundness DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate LimitGate DualOpen DualReader DualChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import CrossBase.
From Joint Require Import CrossSelector CrossCall.
From Joint Require Import CrossView CrossLevel.
From Joint Require Import CrossInfer.
From Joint Require Import CrossCheck CrossRun.
From Joint Require DualPrefix.
From Joint Require Import PureMoreTransport BlockWeakening.
From Joint Require SingletonBridge IotaBridge.
Section Call.
Context {ps:list name} {v:level} {V:VLevel} (reader:vlevel_of_level ps v = Some V)
    (valid:check_level ps v = Accept tt) (b i:bool).
Let W := length ps.
Let D := map (vinstL [V]) G.
Let x := vinstL [V] (X b i).
Let T := vinstL [V] (Z b i).

Lemma reads :
  context ps (bound_context (here v)) = Some D /\
  read ps (length D) (program v b i) = Some x /\
  read ps (length D) (reduct b) = Some (Y b) /\
  read ps (length D) (output v b i) = Some T.
Proof.
  unfold D,x,T. destruct b,i; lazy -[vlevel_of_level]; rewrite reader; repeat split; reflexivity.
Qed.

Lemma allowed_exact : allowed v b i = true <-> b = i \/ vlevel_equiv V VLZero.
Proof. unfold allowed. rewrite orb_true_iff, Bool.eqb_true_iff, (zero_exact reader). reflexivity. Qed.

Theorem checked_iff tail n :
  compare tail ps n v b i = Accept tt <->
  threshold v b i <= n /\ VExprWF E W D x.
Proof.
  unfold x,W,D. rewrite (@check_exact ps v valid tail b i n),
    (@type_exact _ _ (@vlevel_of_level_wf ps v _ reader)), <- allowed_exact.
  unfold verdict. rewrite <- Nat.leb_le.
  destruct (threshold v b i <=? n), (allowed v b i); intuition discriminate.
Qed.
Definition simultaneous ds n :=
  whnf n ds ps (here v) (program v b i) = Accept (reduct b) /\
  infer n ds ps (here v) (program v b i) = Accept (output v b i).

Theorem execution tail n :
  compare tail ps n v b i = Accept tt <-> simultaneous (block ++ tail) n.
Proof.
  unfold simultaneous. fold (call tail ps n v b i).
  rewrite (@check_exact ps v valid tail b i n), (@reduction ps v valid tail b i n),
    (@infer_exact ps v valid tail b i n).
  unfold verdict,threshold. destruct (Bool.eqb b i).
  - destruct n as [|[|[|n]]], (allowed v b i); cbn; intuition discriminate.
  - destruct (6 + cost v <=? n) eqn:bound; [|intuition discriminate].
    apply Nat.leb_le in bound. rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : 3 <= n)).
    destruct (allowed v b i); intuition discriminate.
Qed.

Definition agreement F ds n :=
  exists D x y T,
    context ps (bound_context (here v)) = Some D /\
    read ps (length D) (program v b i) = Some x /\
    read ps (length D) (reduct b) = Some y /\
    read ps (length D) (output v b i) = Some T /\
    VCtxWF F (length ps) D /\ simultaneous ds n /\ VIsDefEq F (length ps) D x y T.

Theorem lifted F tail n : venv_ordered E F ->
  (compare tail ps n v b i = Accept tt <-> agreement F (block ++ tail) n).
Proof.
  intro ord. split.
  - intro run. pose proof (proj1 (execution tail n) run) as sim.
    pose proof (proj2 (proj1 (checked_iff tail n) run)) as ty.
    pose proof (@vlevel_of_level_wf ps v _ reader) as w.
    pose proof (proj1 (@type_exact _ _ w b i) ty) as cond.
    destruct reads as [a [p [r t]]].
    exists D,x,(Y b),T. refine (conj a (conj p (conj r (conj t (conj _ (conj sim _)))))).
    + refine (@theory_context E F _ _ _ (context_wf w)).
      intros W' H j y A eq. exact (VEnvOrdered_preserve_VIsDefEq ord eq).
    + exact (VEnvOrdered_preserve_VIsDefEq ord (@branch_output _ _ w b i cond)).
  - intros (C & a & y & B & _ & _ & _ & _ & _ & sim & _). apply execution. exact sim.
Qed.
End Call.


(** Executable behavior is independent of prior declarations after
    successful admission. The iff for typing by itself uses E, the
    small history over the empty prefix. For the extended history F
    we transfer the actual equation and retain the executable checks. *)
Theorem admitted k prior A trace recs ds :
  VEnvDeclsWF trace A -> DefEqInjectivity A -> SingletonBridge.same_names prior A ->
  admit_inductive k prior [indB] [ctorL;ctorR] recs = Accept ds ->
  exists F,
    ds = block ++ prior /\
    venv_add_induct A (LimitTelescope.decl VLZero) = Some F /\
    VEnvDeclsWF (VDInduct (LimitTelescope.decl VLZero)::trace) F /\ DefEqInjectivity F /\
    SingletonBridge.same_names ds F /\
    forall ps v, check_level ps v = Accept tt ->
    exists V, vlevel_of_level ps v = Some V /\ vlevel_wf (length ps) V /\
    forall b i n,
      let result := check_defeq n ds ps (here v) (program v b i) (reduct b) in
      (result = Accept tt <-> threshold v b i <= n /\
          VExprWF E (length ps) (map (vinstL [V]) G) (vinstL [V] (X b i))) /\
      (result = Accept tt <-> @agreement ps v b i F ds n).
Proof.
  intros hist inj names success.
  destruct (DualPrefix.bridge hist inj names success) as
    (F & -> & _ & add & next & _ & same & _).
  assert (ord : venv_ordered venv_empty A) by (split;cbn;intros;[discriminate|contradiction]).
  destruct (IotaBridge.restrict_block ord add) as (Q & q & sub).
  rewrite LimitTelescope.added in q. injection q as <-.
  exists F. split; [reflexivity|]. split; [exact add|]. split; [exact next|].
  split; [exact (proj2 (DualPrefix.safe_step (VEnvDeclsWF_to_VEnvWF hist) inj add))|].
  split; [exact same|]. intros ps v ok.
  destruct (@check_level_sound_vlevel ps v ok) as [V [readback w]].
  exists V. split; [exact readback|]. split; [exact w|]. intros b i n.
  exact (conj (@checked_iff ps v V readback ok b i prior n)
    (@lifted ps v V readback ok b i F prior n sub)).
Qed.

Print Assumptions reads.
Print Assumptions allowed_exact.
Print Assumptions checked_iff.
Print Assumptions execution.
Print Assumptions lifted.
Print Assumptions admitted.
