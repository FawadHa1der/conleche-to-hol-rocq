(** Public equality with a local argument has a single successful
    threshold, even for a certified global operator with arbitrary
    domain, codomain, declaration style and stored value. *)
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

From Joint Require Import PrefixMatchBridge.
From Joint Require ReferencePublic CallChainSemantic.

Lemma accepted p ok x y f :
  CallChain.answer f (CallChain.pair p ok x y)=Accept tt ->
  ok=true /\ BottomCompare.same x y=true.
Proof.
  unfold CallChain.answer,CallChain.pair.
  destruct ok,(BottomCompare.same x y);cbn [fst snd];destruct (_<=?f);try discriminate;auto.
Qed.

Section Lookup.
Variables (env:environment) (n:name) (s:style) (a c b:Arrows.tree) (v:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] (paint (arr a c)) v).

Theorem numeric G d f :
  let l:=nest n b (S d) in let r:=body (ident b) in
  let result:=repair b<=f /\ BottomCompare.same a (arr b b)=true /\ BottomCompare.same c (arr b b)=true in
  (check_defeq f env [] (ctx G) l r=Accept tt <-> result) /\
  (check_defeq f env [] (ctx G) r l=Accept tt <-> result).
Proof.
  cbv zeta.
  assert (both : BottomCompare.same a (arr b b)=true -> BottomCompare.same c (arr b b)=true ->
    let yes:=if repair b<=?f then Accept tt else Decline OutOfFuel in
    check_defeq f env [] (ctx G) (nest n b (S d)) (body (ident b))=yes /\
    check_defeq f env [] (ctx G) (body (ident b)) (nest n b (S d))=yes).
  { intros ea ec. apply agrees in ea,ec. apply paints in ea,ec.
    change (paint (arr a c)) with (EPi NameAnon BDefault (paint a) (paint c)) in hit.
    rewrite ea,ec in hit. exact (@CallChain.checked env n s b v G d f hit). }
  destruct (BottomCompare.same a (arr b b)) eqn:ea,(BottomCompare.same c (arr b b)) eqn:ec.
  { destruct (both eq_refl eq_refl) as [l r]. rewrite l,r.
    destruct (Nat.leb_spec (repair b) f);intuition (try discriminate;lia). }
  all: rewrite (@CallChain.forward env n s a c b v hit),(@CallChain.backward env n s a c b v hit).
  all: cbn [CallChain.left CallChain.right];split;split;try (intros [_ [bad clash]];congruence).
  all: intro yes;apply accepted in yes as [ok out];unfold CallChainInfer.valid in ok;
    apply andb_true_iff in ok as [first _];try congruence.
  all: apply agrees in out;symmetry in out;apply agrees in out;congruence.
Qed.

Variables (tr:list VDecl) (E:VEnv).
Hypothesis state : certified env tr E.

Theorem public G d f :
  let l:=nest n b (S d) in let r:=body (ident b) in
  let x:=ReferenceWhnfTyped.chain n b (S d) in let y:=ReferenceWhnfTyped.chain n b 0 in
  (check_defeq f env [] (ctx G) l r=Accept tt <->
     repair b<=f /\ VIsDefEqU E 0 (telescope G) x y) /\
  (check_defeq f env [] (ctx G) r l=Accept tt <->
     repair b<=f /\ VIsDefEqU E 0 (telescope G) y x).
Proof.
  cbv zeta. pose proof (@ReferencePublic.operator env n s a c v hit tr E state G) as op.
  pose proof (@CallChainSemantic.equal E (VEnvDeclsWF_to_VEnvWF (history state)) (safe state)
    0 G n a c b op d) as eq.
  destruct (numeric G d f) as [l r]. rewrite l,r,<-eq. split;[tauto|].
  split;intros [le same];split;[assumption|now apply VIsDefEqU_symm|assumption|now apply VIsDefEqU_symm].
Qed.

End Lookup.

Print Assumptions accepted.
Print Assumptions numeric.
Print Assumptions public.
