(** Three declarations, all admitted. The middle operator ignores its
    argument and can be reannotated to reject the inner result. The
    outer operator has the correct domain for either middle header. *)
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

Definition inn := NameNum NameAnon 80%N.
Definition mid := NameNum NameAnon 81%N.
Definition out := NameNum NameAnon 82%N.
Definition mode := definition HintOpaque.
Definition D b := arr b b.
Definition funK a b := Arrows.lam a (ident b).
Definition domain b (good:bool) := if good then D b else b.
Definition init b := BottomAdmit.add [] inn mode (ident (D b)) (D (D b)).
Definition here b good :=
  let a:=domain b good in
  BottomAdmit.add (init b) mid mode (funK a b) (arr a (D b)).
Definition table b good :=
  BottomAdmit.add (here b good) out mode (funK (D b) b) (D (D b)).
Definition inputs b good :=
  let a:=domain b good in
  [BottomAdmit.input inn mode (ident (D b)) (D (D b));
   BottomAdmit.input mid mode (funK a b) (arr a (D b));
   BottomAdmit.input out mode (funK (D b) b) (D (D b))].
Definition setup b good :=
  let a:=domain b good in
  Nat.max (BottomAdmit.cost mode (ident (D b)) (D (D b)))
    (Nat.max (BottomAdmit.cost mode (funK a b) (arr a (D b)))
      (BottomAdmit.cost mode (funK (D b) b) (D (D b)))).
Definition edges b good :=
  [SpineInfer.link out (D b) (D b); SpineInfer.link mid (domain b good) (D b);
   SpineInfer.link inn (D b) (D b)].

Definition query b :=
  EApp (EConst out []) (EApp (EConst mid []) (EApp (EConst inn []) (body (ident b)))).

Lemma found b good : Forall (SpineInfer.found (table b good)) (edges b good).
Proof.
  unfold edges. repeat constructor.
  - exists mode,(body (funK (D b) b)). reflexivity.
  - exists mode,(body (funK (domain b good) b)). reflexivity.
  - exists mode,(body (ident (D b))). reflexivity.
Qed.

Lemma run b good f : setup b good<=f ->
  check_declarations f [] (inputs b good)=Accept (table b good).
Proof.
  unfold setup. cbv zeta. intro le.
  assert (one:admit f [] (BottomAdmit.input inn mode (ident (D b)) (D (D b)))=
    Accept (init b)).
  { apply BottomEntry.accepted. split;[reflexivity|]. split;[reflexivity|].
    split;[right;reflexivity|]. split;[lia|reflexivity]. }
  assert (two:admit f (init b)
    (BottomAdmit.input mid mode (funK (domain b good) b) (arr (domain b good) (D b)))=
    Accept (here b good)).
  { apply BottomEntry.accepted. split;[reflexivity|]. split;[reflexivity|].
    split;[right;reflexivity|]. split;[lia|reflexivity]. }
  unfold inputs. cbn [check_declarations]. rewrite one. cbn [Syntax.bind].
  rewrite two. cbn [Syntax.bind].
  assert (three:admit f (here b good) (BottomAdmit.input out mode (funK (D b) b) (D (D b)))=
    Accept (table b good)).
  { apply BottomEntry.accepted. split;[reflexivity|]. split;[reflexivity|].
    split;[right;reflexivity|]. split;[lia|reflexivity]. }
  now rewrite three.
Qed.

Theorem certified_table b good : certifiable (table b good).
Proof.
  assert (one:certifiable (init b)).
  { apply (proj2 (BottomHistory.histories PrefixMatchBridge.start inn mode (ident (D b)) (D (D b)))).
    split;[reflexivity|right;reflexivity]. }
  destruct one as [tr [E ok]].
  assert (two:certifiable (here b good)).
  { apply (proj2 (BottomHistory.histories ok mid mode (funK (domain b good) b) (arr (domain b good) (D b)))).
    split;[reflexivity|right;reflexivity]. }
  destruct two as [tr' [E' state]].
  apply (proj2 (BottomHistory.histories state out mode (funK (D b) b) (D (D b)))).
  split;[reflexivity|right;reflexivity].
Qed.

Print Assumptions found.
Print Assumptions run.
Print Assumptions certified_table.
