(** WHNF for arbitrary words over all three declarations. Cost depends
    only on the initial run of identities and the first constant (if any).
    Repetitions and arbitrarily long dead suffixes are allowed. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias
  BottomCompare BottomSelfRaw PrefixMatchBridge MotiveDeclHistory.
From Joint Require BottomAdmit BottomEntry BottomHistory BottomSelfBill BottomSelfPublic
  BottomRepair BottomCheck BottomDecision CrossBase ReferenceInfer ReferenceWhnf SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SpineTrap.

Inductive op := I | M | O.
Definition symbol i := match i with I=>inn | M=>mid | O=>out end.
Definition fn b good i :=
  match i with
  | I=>ident (D b)
  | M=>funK (domain b good) b
  | O=>funK (D b) b
  end.
Fixpoint word (w:list op) c :=
  match w with
  | [] => body (ident c)
  | i::u => EApp (EConst (symbol i) []) (word u c)
  end.
Fixpoint length_used (w:list op) :=
  match w with
  | [] => 0
  | I::u => S (length_used u)
  | _::_ => 1
  end.
Fixpoint result_tree (b:Arrows.tree) w c :=
  match w with
  | [] => c
  | I::u => result_tree b u c
  | _::_ => b
  end.

Lemma supported env w c : core_supported env (word w c)=true.
Proof. induction w;[apply BottomSelf.support|assumption]. Qed.

Section Words.
Variables (b c:Arrows.tree) (good:bool) (ps:list name) (g:context).
Let env:=table b good.
Definition red i u := EApp (body (fn b good i)) (word u c).
Definition step n := whnf_round_step (checker n env ps) n env ps g.

Lemma first i w f :
  step (S f) (word (i::w) c) = Accept (WhnfContinue (red i w)).
Proof. destruct i,w;reflexivity. Qed.

Lemma next i w f :
  step (S (S f)) (red I (i::w)) = Accept (WhnfContinue (red i w)).
Proof. destruct i,w;reflexivity. Qed.

Lemma finish a w f :
  step (S f) (EApp (body (funK a b)) (word w c))=Accept (WhnfDone (body (ident b))).
Proof.
  change (Accept (WhnfDone (instantiate_many (body (ident b)) [word w c])) =
    Accept (WhnfDone (body (ident b)))).
  rewrite instantiate_many_single,BottomSelf.form. unfold instantiate. cbn [Syntax.subst].
  now rewrite BottomView.subst.
Qed.

Lemma loop i w m f :
  run_whnf_rounds m (step (S (S f))) (red i w) =
  if length_used (i::w)<=?m then Accept (body (ident (result_tree b (i::w) c)))
  else Decline OutOfFuel.
Proof.
  revert m i. induction w as [|j w ih];intros [|m] [| |];try reflexivity;
    cbn [run_whnf_rounds];unfold red;cbn [fn].
  all: try (rewrite finish;reflexivity).
  change (EApp (body (ident (D b))) (word (j::w) c)) with (red I (j::w)).
  rewrite next. exact (ih m j).
Qed.

Lemma budget w m f :
  run_whnf_rounds m (step f) (word w c) =
    if (Nat.min 2 (length_used w)<=?f) && (S (length_used w)<=?m)
    then Accept (body (ident (result_tree b w c))) else Decline OutOfFuel.
Proof.
  destruct w as [|i w];[destruct m;reflexivity|].
  destruct f as [|f];[destruct m,i;reflexivity|].
  destruct m as [|m];[now rewrite andb_false_r|].
  cbn [run_whnf_rounds]. rewrite first. cbn [Syntax.bind].
  destruct f as [|f].
  - destruct i,w as [|j w],m;try reflexivity;
      cbn [run_whnf_rounds];unfold red;cbn [fn];try (rewrite finish;reflexivity).
    all: destruct j;reflexivity.
  - rewrite loop. destruct i,w as [|[| |] w];reflexivity.
Qed.

Theorem whnf_word w f :
  whnf f env ps g (word w c) =
    if (S (Nat.min 2 (length_used w))<=?f) && (S (length_used w)<=?normal_whnf_rounds)
    then Accept (body (ident (result_tree b w c))) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|]. unfold whnf. rewrite supported.
  exact (budget w normal_whnf_rounds f).
Qed.
End Words.

Print Assumptions supported.
Print Assumptions first.
Print Assumptions next.
Print Assumptions finish.
Print Assumptions loop.
Print Assumptions budget.
Print Assumptions whnf_word.
