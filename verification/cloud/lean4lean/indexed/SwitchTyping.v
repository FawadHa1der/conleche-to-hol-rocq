(** An operational switch can discard either branch. Its typing checks
    both branches. For every nontrivial menu, existence of any type is
    equivalent to every leaf inhabiting the same fixed proposition. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader PrefixMatchBridge
  PrefixMatchStream GenericRank LimitDecl LimitHistory LimitDependent LimitGate LimitTelescope
  TwinTyped TwinHead TwinStep BodyChecks ConvertSweep BodyCalc ConvertGrade
  Arrows LabelledProgram IotaRunTyped SwitchKey SwitchTree SwitchImage.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition v := VLSucc VLZero.
Definition goal := IotaRunTyped.T.
Definition M := VLam (LimitDecl.T v) (VLam (VApp (B v) (VBVar 0)) goal).
Definition K b := match read [] 0 (key b) with Some X => X | None => VBVar 0 end.
Definition node b l r := spine v M l r (tag b v) (K b).

Lemma read_gate ps d b l r L R :
  read ps d l = Some L -> read ps d r = Some R ->
  read ps d (gate b l r) = Some (node b L R).
Proof.
  intros left right. cbn [gate TwinStep.call read]. rewrite left,right. destruct b;reflexivity.
Qed.

Lemma trial b :
  exists A, grade (meet 1 ds []) ds [] [] (key b) = Some A /\
    meet 1 ds [] (tag_type b) A = true.
Proof. destruct b;eexists;split;reflexivity. Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let info := TwinHead.recorded formed state (eq_refl : find_decl nameF ds = Some small).
Let base := proj1 info.
Let head := proj1 (proj2 info).

Lemma index U G b : VHasType E U G (tag b v) (LimitDecl.T v).
Proof.
  pose proof (Forall_cons v (I : vlevel_wf U v) (Forall_nil _)) as ls.
  destruct b.
  - exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (VIsDefEq_instL ls (@tp E []))).
  - exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (VIsDefEq_instL ls (@tq E []))).
Qed.

Lemma key_type b : VHasType E 0 [] (K b) (VApp (B v) (tag b v)).
Proof.
  destruct (trial b) as (A & check & cmp).
  destruct (@ConvertGrade.typed ds tr E [] formed state 1 (key b) [] [] A eq_refl I check)
    as (X & Z & rx & rz & h).
  unfold K. change (read [] 0 (key b) = Some X) in rx. rewrite rx.
  refine (@ConvertSweep.transport ds tr E [] formed state 1 0 [] (tag_type b) A (VApp (B v) (tag b v)) Z X
    I _ rz _ h cmp).
  - destruct b;reflexivity.
  - exists VLZero. exact (VHasType_app (@family_type E (knowsB base) 0 v I []) (index _ _ b)).
Qed.

Lemma key_open U G b : VHasType E U G (K b) (VApp (B v) (tag b v)).
Proof.
  pose proof (VIsDefEq_weak0 G (VEnvWF_closed wf)
    (VIsDefEq_instL (Forall_nil (vlevel_wf U)) (key_type b))) as h.
  destruct b;exact h.
Qed.

Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Lemma body : VHasType E U (LimitDecl.T v::G) (VLam (VApp (B v) (VBVar 0)) goal)
    (VForallE (VApp (B v) (VBVar 0)) (VSort VLZero)).
Proof.
  exact (VHasType_lam (VHasType_app (@family_type E (knowsB base) U v I _)
    (@VDF_bvar E U _ _ _ (VLookupZero (LimitDecl.T v) G))) (@truth_type E U _)).
Qed.

Lemma fibre b t : VHasType E U G t (VApp (B v) (tag b v)) ->
  VIsDefEq E U G (VApp (VApp M (tag b v)) t) goal (VSort VLZero).
Proof.
  intro arg. pose proof (VDF_beta body (index U G b)) as e.
  cbn in e. rewrite vliftN_zero in e.
  change (VIsDefEq E U G (VApp M (tag b v))
    (VLam (VApp (B v) (tag b v)) goal)
    (VForallE (VApp (B v) (tag b v)) (VSort VLZero))) in e.
  exact (VDF_trans (VDF_appDF e arg) (VDF_beta (@truth_type E U _) arg)).
Qed.

Lemma at_minor b : VIsDefEq E U G (VApp (VApp M (tag b v)) (TwinTyped.leaf b v))
    goal (VSort VLZero).
Proof. exact (fibre (@constructor_type E base U G b v I)). Qed.

Lemma necessary b l r : VExprWF E U G (node b l r) ->
  VHasType E U G l goal /\ VHasType E U G r goal.
Proof.
  intros [A src]. destruct (TwinTyped.telescope wf inj head ctx src)
    as (_ & _ & left & right & _).
  exact (conj (VDF_defeqDF (at_minor true) left) (VDF_defeqDF (at_minor false) right)).
Qed.

Lemma sufficient b l r : VHasType E U G l goal -> VHasType E U G r goal ->
  VHasType E U G (node b l r) goal.
Proof.
  intros left right.
  pose proof (@VHasType_const E U G nameF _ [v] head
    (Forall_cons v (I:vlevel_wf U v) (Forall_nil _)) eq_refl) as op.
  pose proof (VHasType_lam (@selector_type E U G v I) body) as mot.
  pose proof (VHasType_app op mot) as f1.
  pose proof (VHasType_app f1 (VDF_defeqDF (VDF_symm (at_minor true)) left)) as f2.
  pose proof (VHasType_app f2 (VDF_defeqDF (VDF_symm (at_minor false)) right)) as f3.
  pose proof (VHasType_app f3 (index U G b)) as f4.
  pose proof (key_open U G b) as k.
  refine (VDF_defeqDF (fibre k) _). destruct b;exact (VHasType_app f4 k).
Qed.
End History.

Fixpoint image q a :=
  match a with
  | program_at t => labelled q t
  | pick b l r => node b (image q l) (image q r)
  end.

Fixpoint all_typed E U G q a :=
  match a with
  | program_at t => VHasType E U G (labelled q t) goal
  | pick _ l r => all_typed E U G q l /\ all_typed E U G q r
  end.

Theorem reading ps d p q a : reads ps d p q -> well d a ->
  read ps d (code p a) = Some (image q a).
Proof.
  intro rd. induction a as [t|b l ih r jh];intro ok.
  - exact (emit_read rd ok).
  - exact (read_gate b (ih (proj1 ok)) (jh (proj2 ok))).
Qed.

Section Tree.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E)
  {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Theorem branches q a : VHasType E U G (image q a) goal <-> all_typed E U G q a.
Proof.
  induction a as [t|b l ih r jh];[reflexivity|].
  cbn [all_typed image]. rewrite <- ih, <- jh. split.
  - intro ok. exact (necessary formed state ctx (ex_intro _ goal ok)).
  - intros [x y]. exact (sufficient formed state b x y).
Qed.

Theorem exact q b l r :
  VExprWF E U G (image q (pick b l r)) <-> all_typed E U G q (pick b l r).
Proof.
  rewrite <- branches. split.
  - intro h. destruct (necessary formed state ctx h) as [x y]. exact (sufficient formed state b x y).
  - intro h. exact (ex_intro _ goal h).
Qed.

Theorem read_exact ps d p q b l r X :
  reads ps d p q -> well d (pick b l r) -> read ps d (code p (pick b l r)) = Some X ->
  (VExprWF E U G X <-> all_typed E U G q (pick b l r)).
Proof.
  intros rd sc rx. rewrite (reading rd sc) in rx. injection rx as <-. apply exact.
Qed.
End Tree.

Print Assumptions read_gate.
Print Assumptions trial.
Print Assumptions index.
Print Assumptions key_type.
Print Assumptions key_open.
Print Assumptions body.
Print Assumptions fibre.
Print Assumptions at_minor.
Print Assumptions necessary.
Print Assumptions sufficient.
Print Assumptions reading.
Print Assumptions branches.
Print Assumptions exact.
Print Assumptions read_exact.
