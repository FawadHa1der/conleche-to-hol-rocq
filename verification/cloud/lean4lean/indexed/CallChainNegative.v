(** A negative control inside a freshly admitted, certified environment.
    A shared WHNF together with successful raw equality in both orders
    does not guarantee a public equality. The argument has type b → b,
    while the constant function expects b. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
From Joint Require Import BottomCompare BottomSelfRaw ReferenceWhnfChain.
From Joint Require BottomSelfBill BottomSelfPublic BottomRepair BottomCheck
  BottomDecision ReferenceInfer ReferenceWhnf ReferenceWhnfTyped CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import BottomWorld.
From Joint Require CallChainInfer CallChainRaw CallChain.

From Stdlib Require Import NArith.
From LeanPort Require Import Primitives.
From Joint Require Import PrefixMatchBridge MotiveDeclHistory CallChainConstant.
From Joint Require BottomAdmit BottomEntry BottomHistory ReferencePublic
  CallChainSemantic CallChainCap.

Section Lookup.
Variables (env:environment) (n:name) (s:style) (b:Arrows.tree).
Hypothesis hit : find_decl n env=Some (stored s n b).

Theorem rejects G d f :
  let no:=if 6+L b<=?f then Reject TypeMismatch else Decline OutOfFuel in
  check_defeq f env [] (ctx G) (nest n b (S d)) (body (ident b))=no /\
  check_defeq f env [] (ctx G) (body (ident b)) (nest n b (S d))=no.
Proof.
  cbv zeta.
  rewrite (@CallChain.forward env n s b (arr b b) b _ hit G (S d) f),
    (@CallChain.backward env n s b (arr b b) b _ hit G (S d) f).
  destruct (BottomSelfBill.double b) as [bad [_ [price _]]].
  cbn [CallChain.left CallChain.right]. unfold CallChainInfer.valid,CallChainInfer.price.
  now rewrite bad,price.
Qed.

Theorem ill_typed tr E G d : certified env tr E ->
  ~VExprWF E 0 (telescope G) (ReferenceWhnfTyped.chain n b (S d)).
Proof.
  intros state ok.
  pose proof (@ReferencePublic.operator env n s b (arr b b) _ hit tr E state G) as op.
  pose proof (@CallChainSemantic.first E (VEnvDeclsWF_to_VEnvWF (history state)) (safe state)
    0 G n b (arr b b) b op d ok) as bad.
  rewrite (proj1 (BottomSelfBill.double b)) in bad. discriminate.
Qed.

Definition witness_fuel:=Nat.max (repair b) (6+L b).

Theorem contrast G d f : ReferenceWhnf.opens s=true -> witness_fuel<=f ->
  let x:=nest n b (S d) in let y:=body (ident b) in let g:=ctx G in
  whnf f env [] g x=Accept y /\ whnf f env [] g y=Accept y /\
  defeq f env [] g x y=Accept true /\ defeq f env [] g y x=Accept true /\
  check_defeq f env [] g x y=Reject TypeMismatch /\
  check_defeq f env [] g y x=Reject TypeMismatch.
Proof.
  intros active enough. unfold witness_fuel in enough. cbv zeta.
  destruct (@CallChainRaw.repaired env n s b b _ (ctx G) d f hit) as [lr rl].
  destruct (rejects G d f) as [no on].
  rewrite (@reduction env n s b hit [] (ctx G) d f),active,CallChainCap.local_whnf,
    lr,rl,no,on.
  rewrite (proj2 (Nat.leb_le 1 f) ltac:(lia)), (proj2 (Nat.leb_le 2 f) ltac:(lia)),
    (proj2 (Nat.leb_le (repair b) f) ltac:(lia)), (proj2 (Nat.leb_le (6+L b) f) ltac:(lia)).
  repeat split.
Qed.
End Lookup.

Definition key := NameNum NameAnon 75%N.
Definition mode := definition HintOpaque.
Definition request b := BottomAdmit.input key mode (constant b) (header b).
Definition table b := BottomAdmit.add [] key mode (constant b) (header b).
Definition budget b := Nat.max (BottomAdmit.cost mode (constant b) (header b)) (witness_fuel b).

Lemma installed b : admit (budget b) [] (request b)=Accept (table b) /\ certifiable (table b).
Proof.
  unfold request,table,budget. split.
  - apply BottomEntry.accepted. split;[reflexivity|]. split;[reflexivity|].
    split;[right;reflexivity|]. split;[lia|reflexivity].
  - apply (proj2 (BottomHistory.histories PrefixMatchBridge.start key mode (constant b) (header b))).
    split;[reflexivity|right;reflexivity].
Qed.

Theorem counterexample b d :
  let f:=budget b in let e:=table b in let x:=nest key b (S d) in let y:=body (ident b) in
  admit f [] (request b)=Accept e /\ certifiable e /\
  whnf f e [] empty_context x=Accept y /\ whnf f e [] empty_context y=Accept y /\
  defeq f e [] empty_context x y=Accept true /\ defeq f e [] empty_context y x=Accept true /\
  check_defeq f e [] empty_context x y=Reject TypeMismatch /\
  check_defeq f e [] empty_context y x=Reject TypeMismatch /\
  forall tr E, certified e tr E -> ~VExprWF E 0 [] (ReferenceWhnfTyped.chain key b (S d)).
Proof.
  cbv zeta.
  assert (hit:find_decl key (table b)=Some (stored mode key b)) by reflexivity.
  destruct (installed b) as [added certified].
  destruct (@contrast (table b) key mode b hit [] d (budget b) eq_refl (Nat.le_max_r _ _))
    as (p & q & r & s & t & u).
  split;[assumption|]. split;[assumption|].
  split;[exact p|]. split;[exact q|]. split;[exact r|]. split;[exact s|].
  split;[exact t|]. split;[exact u|].
  intros tr E state. exact (@ill_typed (table b) key mode b hit tr E [] d state).
Qed.

Print Assumptions rejects.
Print Assumptions ill_typed.
Print Assumptions contrast.
Print Assumptions installed.
Print Assumptions counterexample.
