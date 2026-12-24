(** Each layer computes its major by another Direct call. The outer
    motive depends on its index and produces a function returning a
    proposition. An extra argument consumes that function. *)
From Stdlib Require Import String List Arith Bool Lia.
From LeanPort Require Import Syntax Declarations Primitives EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck FamilyStream NestedLoop NestedActive NestedReflect ReadSubBeta NestedPublic PrefixMatchAlias AutoAdmit PositiveAdmit PositiveBatch NestedStream BodyCalc ConvertSweep ConvertGrade.
Import ListNotations.
Local Open Scope string_scope.
Set Implicit Arguments.
Unset Strict Implicit.

Definition link := NameStr NameAnon "copy".
Definition alt := NameStr NameAnon "again".
Definition pi := EPi NameAnon BDefault.
Definition lam := ELam NameAnon BDefault.
Definition x := EBVar 0.
Definition bx := EApp B x.
Definition ty := pi prop bx.
Definition copy := EConst link [].
Definition again := EConst alt [].
Definition submit n t := InputDefinition HintAbbrev n [] ty t InputSafe.
Definition inputs := [submit link (lam prop (major x));submit alt copy].
Definition ds := PrefixMatchAlias.entry (definition HintAbbrev) alt [] ty copy ::
  PrefixMatchAlias.entry (definition HintAbbrev) link [] ty (lam prop (major x)) ::
  block Direct.
Definition g := push_binding empty_context prop None.
Definition inner := lam prop (lam bx (EApp B (EBVar 1))).
Definition clone := lam prop (EApp again x).
Definition branch t := redex LZero inner clone x t.
Fixpoint tree n := match n with
 | 0 => EApp again x
 | S k => branch (tree k)
 end.
Definition outer := lam prop (lam bx (pi (EApp B (EBVar 1)) prop)).
Definition minor := lam prop (lam bx (EBVar 1)).
Definition level := LIMax LZero (LSucc LZero).
Definition fn n := redex level outer minor x (tree n).
Definition term n := EApp (fn n) (major x).
Definition infer_here := grade (meet 2 ds []) ds [] (bound_context g).
Definition answer M t := EApp (EApp M x) t.

Lemma ready : prepare 1 4 (block Direct) inputs = Some ds.
Proof. reflexivity. Qed.

Lemma next t s :
  infer_here t = Some s -> meet 2 ds [] bx s = true ->
  infer_here (branch t) = Some (answer inner t) /\
  infer_here (redex level outer minor x t) = Some (answer outer t).
Proof.
  intros h m. unfold branch,redex,call,infer_here in *.
  cbn [grade] in *.
  rewrite h. change (meet 2 ds [] bx s = true) in m.
  change ((if meet 2 ds [] bx s then Some (answer inner t) else None) = Some (answer inner t) /\
    (if meet 2 ds [] bx s then Some (answer outer t) else None) = Some (answer outer t)).
  now rewrite m.
Qed.

Lemma base n : exists s, infer_here (tree n) = Some s /\ meet 2 ds [] bx s = true.
Proof.
  induction n as [|n [s [h m]]].
  - exists bx. split; reflexivity.
  - exists (answer inner (tree n)). split;[exact (proj1 (@next _ _ h m))|reflexivity].
Qed.

Lemma fn_type n : infer_here (fn n) = Some (answer outer (tree n)).
Proof. destruct (base n) as [s [h m]]. exact (proj2 (@next _ _ h m)). Qed.

Definition G := [VSort VLZero].
Lemma ctx E : VCtxWF E 0 G.
Proof. exact (vctx_cons (G:=[]) I (VHasType_sort E 0 [] VLZero I)). Qed.

Theorem source n tr E : chunks ds -> certified ds tr E ->
  exists X, read [] 1 (term n) = Some X /\ VHasType E 0 G X (VSort VLZero).
Proof.
  intros form state.
  destruct (@ConvertGrade.typed ds tr E [] form state 2 (fn n) (bound_context g)
    G _ eq_refl (ctx E) (fn_type n)) as (F & A & f & a & ft).
  destruct (@ConvertGrade.typed ds tr E [] form state 2 (major x) (bound_context g)
    G bx eq_refl (ctx E) eq_refl) as (P & B' & p & b & pt).
  pose proof (VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state)) as wf.
  destruct (@VIsDefEq_isType E 0 G F F A wf (ctx E) ft) as [u typ].
  destruct (@sweep_sound ds tr E [] form state (answer outer (tree n)) 1 G A _
    a (ctx E) typ) as (D & readD & eq).
  change (Some (VForallE (VApp (VConst owner []) (VBVar 0)) (VSort VLZero)) = Some D) in readD.
  injection readD as <-.
  change (Some (VApp (VConst owner []) (VBVar 0)) = Some B') in b. injection b as <-.
  exists (VApp F P). split.
  - change (read [] 1 (fn n) = Some F) in f.
    change (read [] 1 (major x) = Some P) in p.
    cbn [term read]. now rewrite f,p.
  - exact (VHasType_app (VDF_defeqDF eq ft) pt).
Qed.

Example actual :
  whnf 8 ds [] g (term 3) = Accept x /\ whnf 7 ds [] g (term 3) = Decline OutOfFuel /\
  check_defeq 30 ds [] g (term 3) x = Accept tt.
Proof. repeat split;reflexivity. Qed.

Local Abbreviation walk := (plan ds [] g).
Lemma copied : walk (tree 0) (major x) (bill 1 2 3).
Proof.
  refine (@NestedPlan.delta ds [] g (EApp again x) 1 (EApp copy x) _ (bill 1 2 2)
    _ eq_refl eq_refl _); [intros [|k];reflexivity|].
  refine (@NestedPlan.delta ds [] g (EApp copy x) 1 (EApp (lam prop (major x)) x) _
    (bill 2 0 1) _ eq_refl eq_refl _); [intros [|k];reflexivity|].
  refine (@NestedPlan.batch ds [] g NameAnon BDefault prop (major x) x [] _ (last 1) _).
  exact (@stop ds [] g (major x) 1 ltac:(intros [|k];reflexivity) eq_refl eq_refl).
Qed.

Lemma clone_run : walk (EApp clone x) (major x) (bill 2 2 3).
Proof.
  exact (@NestedPlan.batch ds [] g NameAnon BDefault prop (EApp again x) x [] _
    (bill 1 2 3) copied).
Qed.

Lemma inner_run n : walk (tree (S n)) (major x) (bill (4+n) 2 3).
Proof.
  assert (enough : 3 <= limit) by (apply Nat.leb_le;reflexivity).
  induction n.
  - exact (@node ds [] g LZero inner clone x (tree 0) x [] _
      (bill 1 2 3) (bill 2 2 3) eq_refl copied enough clone_run).
  - pose proof (@node ds [] g LZero inner clone x (tree (S n)) x [] _
      (bill (4+n) 2 3) (bill 2 2 3) eq_refl IHn enough clone_run) as p.
    replace (bill (4+S n) 2 3) with (fork (bill (4+n) 2 3) (bill 2 2 3)).
    + exact p.
    + unfold fork,need. cbn [here later turns]. f_equal;lia.
Qed.

Definition depth n := match n with 0 => 3 | S j => 5+j end.
Lemma return_run : walk (EApp (EApp minor x) (major x)) x (bill 1 0 1).
Proof.
  exact (@NestedPlan.batch ds [] g NameAnon BDefault prop (lam bx (EBVar 1))
    x [major x] x (last 0) (@stop ds [] g x 0 (fun k => eq_refl) eq_refl eq_refl)).
Qed.

Lemma whole n : walk (term n) x (bill (depth n) 0 1).
Proof.
  assert (enough : 3 <= limit) by (apply Nat.leb_le;reflexivity).
  destruct n.
  - exact (@node ds [] g level outer minor x (tree 0) x [major x] x
      (bill 1 2 3) (bill 1 0 1) eq_refl copied enough return_run).
  - replace (bill (depth (S n)) 0 1) with (fork (bill (4+n) 2 3) (bill 1 0 1)).
    + exact (@node ds [] g level outer minor x (tree (S n)) x [major x] x
        _ _ eq_refl (inner_run n) enough return_run).
    + unfold fork,need. cbn [here later turns depth]. f_equal;lia.
Qed.

Theorem all_depths :
  attempt 2 Direct true = Accept (block Direct) /\
  check_declarations 6 (block Direct) inputs = Accept ds /\
  exists E, rebuild ds = Some E /\ SingletonBridge.sound E /\
    forall n, (forall f, whnf f ds [] g (term n) = timed (S (depth n)) f x) /\
      exists X, read [] 1 (term n) = Some X /\ VIsDefEq E 0 G X (VBVar 0) (VSort VLZero).
Proof.
  destruct (install ready) as (direct & checked & form & tr & E & len & cert & r & corr & safe & runs).
  split;[assumption|]. split;[assumption|]. exists E.
  split;[assumption|]. split;[assumption|]. intro n.
  destruct (source n form cert) as [X [rx tyX]].
  assert (hit : entries ds Direct) by (split;reflexivity).
  assert (cost : forall f, whnf f ds [] g (term n) = timed (S (depth n)) f x).
  { intro f. rewrite (public form hit (whole n) rx).
    unfold need. cbn [here later turns]. rewrite Nat.max_0_r. reflexivity. }
  split;[exact cost|].
  assert (slots_ok : slots g 1).
  { intros [|j] p;[exists prop;reflexivity|lia]. }
  pose proof (cost (S (depth n))) as run. unfold timed in run. rewrite Nat.leb_refl in run.
  destruct (runs [] g 1 (term n) X _ x slots_ok rx run) as (_ & Y & _ & _ & ry & eq).
  change (Some (VBVar 0) = Some Y) in ry. injection ry as <-.
  exists X. exact (conj rx (proj2 (eq G) _ (ctx E) tyX)).
Qed.

Definition crossed := EApp (redex level outer minor x (major bx)) (major x).
Example mismatch :
  whnf 5 ds [] g crossed = Accept bx /\
  defeq 20 ds [] g crossed bx = Accept true /\
  check_defeq 20 ds [] g crossed bx = Reject TypeMismatch.
Proof. repeat split;reflexivity. Qed.

Print Assumptions ready.
Print Assumptions next.
Print Assumptions base.
Print Assumptions fn_type.
Print Assumptions ctx.
Print Assumptions source.
Print Assumptions actual.
Print Assumptions copied.
Print Assumptions clone_run.
Print Assumptions inner_run.
Print Assumptions return_run.
Print Assumptions whole.
Print Assumptions all_depths.
Print Assumptions mismatch.
