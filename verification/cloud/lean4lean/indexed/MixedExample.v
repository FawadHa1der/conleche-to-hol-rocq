(** A Direct call can compute a constructor for a dual call and
    vice versa. Iterate both and return a proposition. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck
  FamilyStream NestedLoop NestedActive NestedReflect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import MixedLoop LimitDecl LimitGate TwinTyped TwinStep.
From Joint Require Reopen.
From Joint Require Import TwinCore MixedPublic BodyChecks ConvertSweep BodyCalc ConvertGrade.
From Joint Require SingletonBridge BodyStream.

Definition x := EBVar 0.
Definition g := push_binding empty_context prop None.
Definition G := [VSort VLZero].
Definition lam := ELam NameAnon BDefault.
Definition box := EApp Singleton.B x.
Definition a := EConst nameL [one].
Definition index := selector one 1.
Definition code := EApp (EConst nameB [one]) index.
Definition mot := lam (eT one) (lam (EApp (EConst nameB [one]) x)
  (EApp Singleton.B (EBVar 2))).
Definition push t := TwinStep.call one mot (TypedIotaBridge.major x) (TypedIotaBridge.major x) index t.
Definition back := lam prop (lam box code).
Definition pop t := redex LZero back (lam prop a) x t.
Fixpoint chain n := match n with
  | 0 => a
  | S j => pop (push (chain j))
  end.
Definition outer := lam prop (lam box prop).
Definition answer t := redex one outer (lam prop x) x t.
Definition term n := answer (push (chain n)).
Definition infer_here := grade (meet 1 ds []) ds [] (bound_context g).
Definition returns t T := exists R, infer_here t = Some R /\ meet 1 ds [] T R = true.

Lemma up t : returns t code -> returns (push t) box.
Proof.
  intros [R [h ok]]. unfold push,TwinStep.call,returns,infer_here in *.
  cbn [grade] in *. rewrite h.
  exists (EApp (EApp mot index) t). split;[|reflexivity].
  change ((if meet 1 ds [] code R then Some (EApp (EApp mot index) t) else None) = Some (EApp (EApp mot index) t)).
  now rewrite ok.
Qed.

Lemma down t : returns t box -> returns (pop t) code /\ returns (answer t) prop.
Proof.
  intros [R [h ok]]. unfold pop,answer,redex,ExecutableIota.call,returns,infer_here in *.
  cbn [grade] in *. rewrite h. split.
  - exists (EApp (EApp back x) t). split;[|reflexivity].
    change ((if meet 1 ds [] box R then Some (EApp (EApp back x) t) else None) = Some (EApp (EApp back x) t)).
    now rewrite ok.
  - exists (EApp (EApp outer x) t). split;[|reflexivity].
    change ((if meet 1 ds [] box R then Some (EApp (EApp outer x) t) else None) = Some (EApp (EApp outer x) t)).
    now rewrite ok.
Qed.

Lemma result n : returns (term n) prop.
Proof.
  enough (h : returns (chain n) code) by exact (proj2 (down (up h))).
  induction n as [|n ih].
  - exists code. split;reflexivity.
  - exact (proj1 (down (up ih))).
Qed.

Lemma ctx E : VCtxWF E 0 G.
Proof. exact (vctx_cons (G:=[]) I (VHasType_sort E 0 [] VLZero I)). Qed.

Theorem source n tr E : chunks ds -> certified ds tr E ->
  exists X, read [] 1 (term n) = Some X /\ VHasType E 0 G X (VSort VLZero).
Proof.
  intros form state. destruct (result n) as [R [inf match_ty]].
  destruct (@ConvertGrade.typed ds tr E [] form state 1 (term n) (bound_context g)
    G _ eq_refl (ctx E) inf) as (X & T & rx & rt & ty).
  exists X. split;[exact rx|].
  exact (@ConvertSweep.transport ds tr E [] form state 1 1 G prop R (VSort VLZero) T X
    (ctx E) eq_refl rt ltac:(eexists;exact (VHasType_sort E 0 G VLZero I)) ty match_ty).
Qed.

Definition costs t z m := forall k, whnf_method (checker (S k) ds []) g t = timed m k z.

Lemma finish t z m : profile ds [] g t z m ->
  core_reduce_native z = Accept None -> core_unfold ds [] z = Accept None ->
  costs t z m.
Proof.
  intros work hook done.
  assert (path : completes ds [] g t z (last m)).
  { exists z. split;[exact work|]. intros r j input run. unfold whnf_loop.
    cbn [run_whnf_rounds]. rewrite (NestedPlan.outer (ds:=ds) eq_refl hook run).
    unfold finish_whnf_unfold. now rewrite done. }
  intro k. pose proof (NestedPlan.loop (b:=last m) (Nat.lt_0_succ 0) path limit k) as out.
  unfold need in out. cbn [here later last] in out. now rewrite Nat.max_0_r in out.
Qed.

Lemma to_box t m : costs t a m ->
  costs (push t) (TypedIotaBridge.major x) (Nat.max (S m) 3).
Proof.
  intros first. apply finish;[|reflexivity|reflexivity].
  intros [|k];[reflexivity|].
  assert (hit : both ds) by (constructor;reflexivity).
  etransitivity;[exact (@TwinCore.run ds [] g hit one eq_refl mot
    (TypedIotaBridge.major x) (TypedIotaBridge.major x) index t [] k)|].
  specialize (first k). unfold core_to_constructor. rewrite first. unfold timed.
  destruct (Nat.leb_spec m k).
  - destruct (Nat.leb_spec (Nat.max (S m) 3) (S k));destruct k as [|[|k]];try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max (S m) 3) (S k));try lia;reflexivity.
Qed.

Lemma from_box t m : costs t (TypedIotaBridge.major x) m ->
  costs (pop t) a (Nat.max (S m) 3) /\ costs (answer t) x (Nat.max (S m) 3).
Proof.
  intros first. assert (hit : entries ds Direct) by (split;reflexivity).
  split;apply finish;try reflexivity.
  - apply (@through ds [] g hit LZero eq_refl back (lam prop a) x t [] x a m 1);
      [assumption|intros [|k];reflexivity].
  - apply (@through ds [] g hit one eq_refl outer (lam prop x) x t [] x x m 1);
      [assumption|intros [|k];reflexivity].
Qed.

Lemma work n : costs (push (chain n)) (TypedIotaBridge.major x) (3+2*n).
Proof.
  induction n.
  - exact (@to_box a 0 (fun k => eq_refl)).
  - specialize (IHn). pose proof (to_box (proj1 (from_box IHn))) as step.
    replace (3+2*S n) with (Nat.max (S (Nat.max (S (3+2*n)) 3)) 3) by lia.
    exact step.
Qed.

Theorem all_depths :
  BodyStream.process [] (test 2) = Accept ds /\
  exists E, rebuild ds = Some E /\ SingletonBridge.sound E /\
    forall n, (forall f, whnf f ds [] g (term n) = timed (5+2*n) f x) /\
      exists X, read [] 1 (term n) = Some X /\ VIsDefEq E 0 G X (VBVar 0) (VSort VLZero).
Proof.
  split;[reflexivity|].
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & form & rb & _ & safe).
  exists E. split;[assumption|]. split;[assumption|]. intro n.
  destruct (source n form state) as [X [rx ty]].
  assert (cost : forall f, whnf f ds [] g (term n) = timed (5+2*n) f x).
  { intros [|k];[reflexivity|]. unfold whnf. rewrite (read_supported rx ds).
    pose proof (proj2 (from_box (work n)) k) as step.
    replace (Nat.max (S (3+2*n)) 3) with (4+2*n) in step by lia. exact step. }
  split;[exact cost|].
  assert (local : slots g 1) by (intros [|j] p;[exists prop;reflexivity|lia]).
  pose proof (cost (5+2*n)) as run. unfold timed in run. rewrite Nat.leb_refl in run.
  destruct (@with_dual ds tr E form state eq_refl [] g 1 (term n) X _ x local rx run)
    as (_ & Y & _ & _ & ry & eq).
  change (Some (VBVar 0) = Some Y) in ry. injection ry as <-.
  exists X. exact (conj rx (proj2 (eq G) _ (ctx E) ty)).
Qed.

Definition via w b := answer (TwinStep.call one mot (TypedIotaBridge.major x)
  (TypedIotaBridge.major x) (selector one b) (EConst nameL [w])).

Example controls :
  whnf 8 ds [] g (term 2) = Decline OutOfFuel /\
  whnf 9 ds [] g (term 2) = Accept x /\
  check_defeq 24 ds [] g (term 2) x = Accept tt /\
  whnf 5 ds [] g (via one 0) = Accept x /\
  check_defeq 24 ds [] g (via one 0) x = Reject TypeMismatch /\
  check_defeq 24 ds [] g (via (LMax one LZero) 1) x = Accept tt /\
  whnf 5 ds [] g (via LZero 1) = Accept x /\
  check_defeq 24 ds [] g (via LZero 1) x = Reject TypeMismatch.
Proof. repeat split;reflexivity. Qed.

Print Assumptions up.
Print Assumptions down.
Print Assumptions result.
Print Assumptions ctx.
Print Assumptions source.
Print Assumptions finish.
Print Assumptions to_box.
Print Assumptions from_box.
Print Assumptions work.
Print Assumptions all_depths.
Print Assumptions controls.
