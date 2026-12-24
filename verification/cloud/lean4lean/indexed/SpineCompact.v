(** A constant number of fields summarizes a block of arbitrary
    length. Its innermost domain is the sole comparison still owed.
    Given that the boundary matches, a stored sample reports the
    decisive internal fuel and result, including internal mismatch.
    A failed input bypasses both boundary and internal comparisons. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SpineType LimitGate BottomHistory.
From Joint Require Import SpineAdmit.

Local Unset Lia Cache.
Definition summary := option (Arrows.tree * sample).
Definition execute (q:summary) (x:sample) : sample :=
  match q with
  | None => x
  | Some (a,(k,w)) =>
    match snd x with
    | fails e => (Nat.max 1 (fst x),fails e)
    | returns b =>
      let n:=Nat.max 1 (Nat.max (fst x) (BottomCompare.bill a b)) in
      if BottomCompare.same a b then (Nat.max n k,w) else (n,fails TypeMismatch)
    end
  end.

Definition compose (outer inner:summary) : summary :=
  match outer,inner with
  | None,_ => inner
  | _,None => outer
  | _,Some (a,x) => Some (a,execute outer x)
  end.

Lemma action q r x :
  execute (compose q r) x=execute q (execute r x).
Proof.
  destruct q as [[a [k w]]|],r as [[b [j v]]|];try reflexivity.
  destruct x as [n [c|e]],v as [d|d];cbn [compose execute fst snd];
    try destruct (BottomCompare.same b c);cbn [fst snd];
    try destruct (BottomCompare.same a d);f_equal;lia.
Qed.

Theorem associative p q r :
  compose (compose p q) r=compose p (compose q r).
Proof.
  destruct p as [[a x]|],q as [[b y]|],r as [[c z]|];try reflexivity.
  exact (f_equal (fun s=>Some (c,s)) (action (Some (a,x)) (Some (b,y)) z)).
Qed.

(** Squaring suffices even when the block is not an endomorphism.
    The second copy tests the feedback boundary, and every subsequent
    copy either propagates a failure or repeats a paid comparison. *)
Theorem stabilizes q : compose q (compose q q)=compose q q.
Proof.
  destruct q as [[a [k [b|e]]]|];[| |reflexivity];cbn [compose execute fst snd].
  - destruct (BottomCompare.same a b) eqn:eq;cbn [fst snd];[rewrite eq|];
      do 3 f_equal;lia.
  - do 3 f_equal;lia.
Qed.

Definition single e : summary := Some (dom e,(1,returns (cod e))).
Definition pack es := fold_right (fun e r=>compose (single e) r) None es.

Lemma apply_single e x :
  execute (single e) x=supplied (dom e) (cod e) x.
Proof.
  destruct x as [n [a|d]];[|reflexivity].
  cbn [single execute supplied fst snd].
  destruct (BottomCompare.same (dom e) a);f_equal;lia.
Qed.

Theorem packed es G t :
  cost es G t=execute (pack es) (analyze G t).
Proof.
  induction es as [|e es ih];[reflexivity|].
  change (supplied (dom e) (cod e) (cost es G t)=
    execute (compose (single e) (pack es)) (analyze G t)).
  now rewrite action,apply_single,ih.
Qed.

Theorem append xs ys : pack (xs++ys)=compose (pack xs) (pack ys).
Proof.
  induction xs as [|e xs ih];[reflexivity|].
  change (compose (single e) (pack (xs++ys))=compose (compose (single e) (pack xs)) (pack ys)).
  now rewrite associative,ih.
Qed.

Fixpoint copies (xs:list edge) (n:nat) :=
  match n with 0=>[] | S k=>xs++copies xs k end.

Theorem square xs n : pack (copies xs (2+n))=compose (pack xs) (pack xs).
Proof.
  induction n as [|n ih].
  - cbn [copies Nat.add]. rewrite app_nil_r. apply append.
  - change (pack (xs++copies xs (2+n))=compose (pack xs) (pack xs)). now rewrite append,ih,stabilizes.
Qed.

Theorem replace outer inner xs ys G t : pack xs=pack ys ->
  cost (outer++xs++inner) G t=cost (outer++ys++inner) G t.
Proof. intro eq. now rewrite !packed,!append,eq. Qed.

Section Context.
Variables (outer xs inner:list edge) (n:nat).
Let block d:=outer++copies xs (2+d)++inner.

Theorem saturation G t : cost (block n) G t=cost (block 0) G t.
Proof. apply replace. now rewrite !square. Qed.

Variable env:environment.
Hypothesis all:Forall (found env) (outer++xs++inner).

Lemma links d : Forall (found env) (block d).
Proof.
  rewrite !Forall_app in all. destruct all as [left [mid right]].
  unfold block. rewrite !Forall_app. split;[assumption|]. split;[|assumption].
  generalize (2+d). intro k. induction k;[constructor|]. now apply Forall_app.
Qed.

Theorem checker G t c f :
  infer f env [] (ctx G) (term (block n) t)=infer f env [] (ctx G) (term (block 0) t) /\
  check f env [] (ctx G) (term (block n) t) (paint c)=
    check f env [] (ctx G) (term (block 0) t) (paint c).
Proof.
  rewrite !SpineInfer.inference,!SpineInfer.checking by apply links.
  now rewrite saturation.
Qed.

Theorem admission m s t c f : s<>assumption ->
  (admit f env (request m s (block n) t c)=Accept (extend env m s (block n) t c) <->
   admit f env (request m s (block 0) t c)=Accept (extend env m s (block 0) t c)).
Proof.
  intro val. rewrite !SpineAdmit.admission by first [assumption|apply links].
  unfold fits,charge. rewrite saturation. tauto.
Qed.

Theorem typing tr E G t Y : certified env tr E ->
  (VHasType E 0 (telescope G) (readback (block n) t) Y <->
   VHasType E 0 (telescope G) (readback (block 0) t) Y).
Proof.
  intro state. pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
  assert (view : forall d, Forall (SpineType.declares E 0 G) (block d)).
  { intro d. exact (@SpineType.lookup env tr E G (block d) state (links d)). }
  rewrite (@SpineType.principal E wf (safe state) 0 G _ t Y (view n)),
    (@SpineType.principal E wf (safe state) 0 G _ t Y (view 0)).
  now rewrite saturation.
Qed.
End Context.

Print Assumptions action.
Print Assumptions associative.
Print Assumptions stabilizes.
Print Assumptions apply_single.
Print Assumptions packed.
Print Assumptions append.
Print Assumptions square.
Print Assumptions replace.
Print Assumptions saturation.
Print Assumptions links.
Print Assumptions checker.
Print Assumptions admission.
Print Assumptions typing.
