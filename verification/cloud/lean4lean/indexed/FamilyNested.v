(** Arbitrarily many occurrences of the indexed family in the indices
    themselves. No preconditions of index typing or comparison. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota IndexedDecl IndexedHistory
  PrefixMatchRead PrefixMatchReplay PrefixMatch PrefixMatchBridge PrefixMatchInst
  PrefixMatchAlias PrefixMatchStream PrefixMatchDelta CallReader ArrowReader
  RunHeadDelta ConvertSweep TypedIota TypedIotaExact OpenIotaHistory TypedIotaBridge
  FamilyHead FamilySchedule FamilyBlocks FamilyStream BodyChecks OpenIotaChecks IndexMismatch StratChain Conservative.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint layers n p := match n with 0 => p | S k => VApp B (layers k p) end.

Section Exact.
Context {ds:environment} {tr:list VDecl} {E:VEnv}
  (formed:chunks ds) (state:certified ds tr E) (hit:entries ds Direct)
  {W:nat} {G:list VExpr} (ctx:VCtxWF E W G).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inject := safe state.
Let installed := recorded formed state hit.

Theorem layers_iff n x y :
  VIsDefEq E W G (layers n x) (layers n y) prop <->
  VIsDefEq E W G x y prop.
Proof.
  induction n as [|n ih];[reflexivity|]. rewrite <- ih. split.
  - intro eq. pose proof (cancel formed state hit ctx eq) as args.
    exact (VIsDefEqU_of_l wf inject ctx args
      (proj1 (TypedIotaExact.argument wf inject ctx (tb (proj1 installed) _) (VIsDefEq_refl_l eq)))).
  - intro eq. exact (VDF_appDF (tb (proj1 installed) _) eq).
Qed.

Theorem test_iff n x y :
  VExprWF E W G (test (layers n x) (layers n y)) <->
  VIsDefEq E W G x y prop.
Proof.
  rewrite <- (layers_iff n x y). split.
  - intros [T ty]. exact (proj1 (FamilyStream.computes formed state hit ctx ty)).
  - intro h. exists prop.
    exact (probe wf inject installed ctx (VIsDefEq_refl_l h) (VIsDefEq_refl_r h)
      (ex_intro _ _ (VDF_appDF (tb (proj1 installed) _) (VDF_symm h)))).
Qed.

Theorem impossible n v M m T :
  ~ VHasType E W G
    (direct v M m (layers n Closed.top) (VApp C (layers n strat_bottom))) T.
Proof.
  intro h. pose proof (proj1 (FamilyStream.computes formed state hit ctx h)) as eq.
  pose proof (proj1 (layers_iff n _ _) eq) as clash.
  destruct (VIsDefEqU_forallE_inv wf inject ctx (ex_intro _ _ clash)) as [[u dom] _].
  exact (defeq_sort_forallE_inv inject ctx (ex_intro _ _ (VDF_symm dom))).
Qed.
End Exact.

Definition wrapped e := EApp Singleton.B e.
Definition run := direct_test (wrapped supplied) (wrapped actual).
Definition bad := direct_test (wrapped truth) (wrapped bottom).

Example public :
  (forall k, meet k BodyChecks.ds [] (wrapped supplied) (wrapped actual) = false) /\
  whnf 10 BodyChecks.ds [] local run = Accept (wrapped actual) /\
  check_defeq 20 BodyChecks.ds [] local run (wrapped actual) = Accept tt /\
  whnf 10 BodyChecks.ds [] empty_context bad = Accept (wrapped bottom) /\
  defeq 20 BodyChecks.ds [] empty_context bad (wrapped bottom) = Accept true /\
  check_defeq 20 BodyChecks.ds [] empty_context bad (wrapped bottom) = Reject TypeMismatch.
Proof.
  split; [intro k; induction k;[reflexivity|exact IHk]|].
  repeat split;reflexivity.
Qed.

Theorem mixed :
  exists E, rebuild BodyChecks.ds = Some E /\
    read [] 2 run = Some (test (layers 1 i) (layers 1 p)) /\
    VIsDefEq E 0 telescope (test (layers 1 i) (layers 1 p)) (layers 1 p) prop /\
    read [] 0 bad = Some (test (layers 1 Closed.top) (layers 1 strat_bottom)) /\
    (forall n, ~ VExprWF E 0 [] (test (layers n Closed.top) (layers n strat_bottom))).
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & built & _).
  assert (hit : entries BodyChecks.ds Direct) by (split;reflexivity).
  pose proof (telescope_valid E) as ctx.
  pose proof (proj2 (layers_iff formed state hit ctx 1 _ _) (VDF_symm (eta E))) as eq.
  pose proof (probe (VEnvDeclsWF_to_VEnvWF (history state)) (safe state)
    (recorded formed state hit) ctx (VIsDefEq_refl_l eq) (VIsDefEq_refl_r eq)
    (ex_intro _ _ (VDF_appDF (tb (proj1 (recorded formed state hit)) _) (VDF_symm eq)))) as ty.
  pose proof (proj2 (FamilyStream.computes formed state hit ctx ty)) as reduced.
  exists E. split;[exact built|]. split;[reflexivity|]. split.
  - exact (VDF_trans reduced (id_beta (VIsDefEq_refl_r eq))).
  - split;[reflexivity|]. intros n [T h].
    exact (@impossible BodyChecks.ds tr E formed state hit 0 [] I n _ _ _ T h).
Qed.

Print Assumptions layers_iff.
Print Assumptions test_iff.
Print Assumptions impossible.
Print Assumptions public.
Print Assumptions mixed.
