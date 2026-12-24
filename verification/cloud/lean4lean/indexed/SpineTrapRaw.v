(** Ignoring a malformed inner edge is invisible to both of these raw
    observations at *every* fuel. Both tables have the same outer entry. *)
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

Section Test.
Variable b : Arrows.tree.
Variable good : bool.
Variable g : context.

Lemma supported : core_supported (table b good) (query b)=true.
Proof. exact (@BottomSelf.support (table b good) b). Qed.

Theorem reduction f :
  whnf f (table b good) [] g (query b) =
    if 2<=?f then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  destruct f as [|[|f]];[reflexivity| |];unfold whnf;rewrite supported;[reflexivity|].
  change (run_whnf_rounds (whnf_round_limit NormalReduction)
    (whnf_round_step (checker (S f) (table b good) []) (S f) (table b good) [] g)
    (query b) = Accept (body (ident b))).
  destruct (ReferenceWhnf.two NormalReduction) as [m eq]. rewrite eq.
  set (x:=EApp (EConst mid []) (EApp (EConst inn []) (body (ident b)))).
  eapply ReferenceWhnf.rounds with (s:=mode) (z:=body (ident b))
    (y:=EApp (body (funK (D b) b)) x);[reflexivity|].
  change (Accept (WhnfDone (instantiate_many (body (ident b)) [x])) =
    Accept (WhnfDone (body (ident b)))).
  rewrite instantiate_many_single,BottomSelf.form. unfold instantiate. cbn [Syntax.subst].
  now rewrite BottomView.subst.
Qed.

Lemma unchecked f :
  read (table b good) g f (query b) =
    if 2<=?f then Accept (paint (D b)) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  change (infer_step (checker f (table b good) []) f (table b good) [] false g
    (EApp (ReferenceInfer.ref out) (EApp (EConst mid []) (EApp (EConst inn []) (body (ident b))))) =
    if 2<=?S f then Accept (paint (D b)) else Decline OutOfFuel).
  cbn [infer_step]. rewrite (@ReferenceInfer.lookup (table b good) out mode
    (paint (D (D b))) (body (funK (D b) b)) f g false eq_refl).
  destruct f as [|f];[reflexivity|]. change (D (D b)) with (arr (D b) (D b)). cbn [Syntax.bind paint].
  rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold instantiate.
  now rewrite BottomView.subst.
Qed.

Theorem conversion f :
  let yes := if repair b<=?f then Accept true else Decline OutOfFuel in
  defeq f (table b good) [] g (query b) (body (ident b))=yes /\
  defeq f (table b good) [] g (body (ident b)) (query b)=yes.
Proof.
  cbv zeta.
  assert (p : fee (D b) (D b)=repair b).
  { unfold fee,repair. unfold D. change (R (arr b b)) with (S (R b)). lia. }
  assert (ok : same (D b) (D b)=true) by (apply agrees;reflexivity).
  rewrite <-p,<-ok. split.
  - apply raw;[apply supported|apply BottomSelf.support|reflexivity|reflexivity| | |].
    + left. now rewrite unchecked.
    + intro. now rewrite unchecked.
    + intro. unfold read. now rewrite unchecked_ident.
  - apply raw;[apply BottomSelf.support|apply supported|reflexivity|reflexivity| | |].
    + right. unfold read. now rewrite unchecked_ident.
    + intro. unfold read. now rewrite unchecked_ident.
    + intro. now rewrite unchecked.
Qed.
End Test.

Print Assumptions supported.
Print Assumptions reduction.
Print Assumptions unchecked.
Print Assumptions conversion.
