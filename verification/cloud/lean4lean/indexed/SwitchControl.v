(** In a tree with leaves I or I I, evaluation at a switch succeeds
    uniformly at the same threshold regardless of how many leaves
    use I I. Typing excludes every such leaf, even in discarded arms. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream BodyChecks Arrows StratChain LabelledProgram
  SwitchTree SwitchTyping.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ident : tm tree := Arrows.lam (leaf 0) (var 0).
Definition dup := app ident ident.
Definition p (_:nat) := bottom.
Definition q (_:nat) := strat_bottom.
Definition value := emit p ident.
Definition fn := VLam strat_bottom (VBVar 0).

Inductive sample : Type :=
| good
| bad
| branch (b:bool) (l r:sample).
Fixpoint menu_of a :=
  match a with
  | good => program_at ident
  | bad => program_at dup
  | branch b l r => pick b (menu_of l) (menu_of r)
  end.
Fixpoint clean a :=
  match a with
  | good => True
  | bad => False
  | branch _ l r => clean l /\ clean r
  end.
Definition term a := code p (menu_of a).
Definition view a := image q (menu_of a).

Lemma scope a : well 0 (menu_of a).
Proof. induction a;cbn;auto. Qed.
Lemma readable a : read [] 0 (term a) = Some (view a).
Proof. exact (@reading [] 0 p q _ (fun _ => eq_refl) (scope a)). Qed.

Lemma answer a : chosen (menu_of a) = ident \/ chosen (menu_of a) = dup.
Proof. induction a as [| |b l ih r jh];[now left|now right|destruct b;assumption]. Qed.

Theorem uniform b l r f :
  let a := branch b l r in
  whnf f ds [] empty_context (term a) =
    if 2*height (menu_of a)+3 <=? f then Accept value else Decline OutOfFuel.
Proof.
  intro a. unfold term. rewrite (@SwitchTree.public [] empty_context 0 p q _
    ltac:(intros i h;lia) (fun _ => eq_refl) (scope a)).
  assert (on : guard (height (menu_of a)) f = (2*height (menu_of a)+3 <=? f))
    by reflexivity.
  rewrite on. destruct (Nat.leb_spec (2*height (menu_of a)+3) f);[|reflexivity].
  assert (enough : 2 <= f - 2*height (menu_of a)) by lia.
  destruct (f - 2*height (menu_of a)) as [|[|k]];try lia.
  destruct (answer a) as [-> | ->];reflexivity.
Qed.

Lemma identity E U G : VHasType E U G fn goal.
Proof.
  exact (VHasType_lam (strat_bottom_typed E U G) (@VDF_bvar E U _ _ _ (VLookupZero strat_bottom G))).
Qed.

Lemma impossible E U G : VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  ~VExprWF E U G (VApp fn fn).
Proof.
  intros wf inj ctx [T h]. pose proof (identity E U G) as id.
  destruct (VHasType_app_inv wf ctx h) as (D & B & f & x).
  destruct (VIsDefEqU_forallE_inv wf inj ctx (VIsDefEq_uniqU wf inj ctx f id))
    as [[u eq] _].
  pose proof (VDF_defeqDF eq x) as cast.
  destruct (VIsDefEqU_forallE_inv wf inj ctx (VIsDefEq_uniqU wf inj ctx cast id))
    as [[w clash] _].
  exact (defeq_sort_forallE_inv inj ctx (ex_intro _ _ clash)).
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E)
  {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).

Lemma all a : all_typed E U G q (menu_of a) <-> clean a.
Proof.
  induction a as [| |b l ih r jh].
  - split;[intros _;exact I|intro;apply identity].
  - split;[intro h;exact (impossible wf (safe state) ctx (ex_intro _ goal h))|intro h;destruct h].
  - cbn [menu_of clean all_typed]. now rewrite ih,jh.
Qed.

Theorem classification a : VExprWF E U G (view a) <-> clean a.
Proof.
  destruct a as [| |b l r].
  - split;[intros _;exact I|intro;exists goal;apply identity].
  - split;[exact (impossible wf (safe state) ctx)|intro h;destruct h].
  - rewrite <- all. exact (SwitchTyping.exact formed state ctx q b _ _).
Qed.
End History.

Definition compare k b t := check_defeq k ds [] empty_context (term (branch b good t)) value.

Example controls :
  compare 8 true good = Accept tt /\ compare 8 true bad = Reject TypeMismatch /\
  compare 8 false good = Accept tt /\ compare 8 false bad = Reject TypeMismatch.
Proof. repeat split;vm_compute;reflexivity. Qed.

Theorem contrast :
  exists E, PrefixMatch.rebuild ds = Some E /\ SingletonBridge.sound E /\
    forall b, VExprWF E 0 [] (view (branch b good good)) /\
      ~ VExprWF E 0 [] (view (branch b good bad)) /\
      forall f, whnf f ds [] empty_context (term (branch b good good)) =
        whnf f ds [] empty_context (term (branch b good bad)).
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & form & rb & _ & ok).
  exists E. split;[assumption|]. split;[assumption|]. intro b.
  rewrite !(@classification tr E form state 0 [] I).
  split;[split;exact I|]. split;[intros [_ no];exact no|].
  intro f. pose proof (uniform b good good f) as yes. pose proof (uniform b good bad f) as no.
  cbv zeta in yes,no. rewrite yes,no. destruct b;reflexivity.
Qed.

Print Assumptions scope.
Print Assumptions readable.
Print Assumptions answer.
Print Assumptions uniform.
Print Assumptions identity.
Print Assumptions impossible.
Print Assumptions all.
Print Assumptions classification.
Print Assumptions controls.
Print Assumptions contrast.
