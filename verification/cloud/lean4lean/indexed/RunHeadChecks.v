(** A single, actually admitted environment. A definition of the identity
    at (Prop -> Prop) may be called arbitrarily often, without recursion
    and with a constant-size environment and bounded
    predecessor depth. A second copy probes the reserved native name. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker Declarations
  SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ArrowReader ArrowMachine PrefixMatch PrefixMatchBridge
  PrefixMatchStream BodyCalc BodyTyping BodyStream RunHeadDelta RunHeadMachine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition pi A B := EPi NameAnon BDefault A B.
Definition id A := ELam NameAnon BDefault A (EBVar 0).
Definition P := ESort LZero.
Definition B := pi P P.
Definition leaf := id P.
Definition fn := id B.
Definition key := NameNum NameAnon 1001%N.
Definition arg := NameNum NameAnon 1002%N.
Definition def n ty e := InputDefinition HintAbbrev n [] ty e InputSafe.
Definition inputs := [def key (pi B B) fn; def arg B leaf; def core_reduce_nat_name (pi B B) fn].
Definition stream := map (plain 4) inputs.
Definition ds := match preflight [] stream with Some env => env | _ => [] end.
Definition app x := EApp (EConst key []) x.
Definition redex x := EApp fn x.
Fixpoint wrap n e := match n with 0 => e | S k => app (wrap k e) end.
Definition chain n := wrap n leaf.
Definition blocked := EApp (EConst core_reduce_nat_name []) (EConst arg []).

Theorem installed :
  length ds = 3 /\ check_declarations 4 [] inputs = Accept ds /\
  exists tr A, certified ds tr A /\ chunks ds /\ rebuild ds = Some A /\ corresponds ds A.
Proof.
  assert (ok : check_declarations 4 [] inputs = Accept ds) by reflexivity.
  assert (ready : preflight [] stream = Some ds) by reflexivity.
  split; [reflexivity|]. split; [exact ok|].
  rewrite <-public_batch in ok.
  destruct (BodyStream.accepted ready ok) as (_ & tr & A & _ & cert & form & built & rel & _).
  exists tr,A. auto.
Qed.

Lemma graded n : grade core_alpha_eq ds [] [] (chain n) = Some B.
Proof.
  induction n as [|n ih]; [reflexivity|].
  unfold chain in *. cbn [wrap app grade]. rewrite ih. reflexivity.
Qed.

Lemma contract x : raw (redex x) x.
Proof. exact (raw_root NameAnon BDefault B (EBVar 0) x). Qed.

Lemma itinerary n : forall e, VRTClosure raw e (chain n) -> route ds [] e leaf (S n).
Proof.
  induction n as [|n ih]; intros e path.
  - exact (@finish ds [] e NameAnon BDefault P (EBVar 0) path).
  - eapply more with (h:=app (chain n)) (z:=redex (chain n)).
    + exact path.
    + exact (@open_head ds [] key [] [chain n] fn eq_refl).
    + destruct n; reflexivity.
    + exact (ih _ (VRTC_head (contract _) VRTC_rfl)).
Qed.

Theorem chain_typed : exists A, rebuild ds = Some A /\ forall n,
  infer 2 ds [] empty_context (chain n) = Accept B /\
  exists X Y T, read [] 0 (chain n) = Some X /\ read [] 0 leaf = Some Y /\
    read [] 0 B = Some T /\ VIsDefEq A 0 [] X Y T.
Proof.
  destruct installed as (_ & _ & tr & A & cert & form & built & rel).
  exists A. split; [assumption|]. intro n.
  destruct (@infer_fast ds A [] _ _ empty_context [] 0 rel eq_refl (graded n))
    as (ok & X & T & src & ty & proof). split; [exact ok|].
  destruct (@route_equal ds tr A [] form cert 0 _ _ _ (@itinerary n _ VRTC_rfl) X src)
    as (Y & dst & eq).
  exists X,Y,T. exact (conj src (conj dst (conj ty (eq [] T I proof)))).
Qed.

(** A native name collision survives admission and successful inference.
    The transparent equation is valid and computes to a lambda in the
    model. The public checker declines before the first delta step. *)
Lemma hook_failure g fuel :
  whnf fuel ds [] g blocked =
    if fuel <? 2 then Decline OutOfFuel else Decline UnsupportedExpression.
Proof. destruct fuel as [|[|k]]; reflexivity. Qed.

Theorem hook_equation :
  infer 2 ds [] empty_context blocked = Accept B /\
  exists A X Y T, rebuild ds = Some A /\
    read [] 0 blocked = Some X /\ read [] 0 leaf = Some Y /\ read [] 0 B = Some T /\
    VIsDefEq A 0 [] X Y T.
Proof.
  destruct installed as (_ & _ & tr & A & cert & form & built & rel).
  destruct (@infer_fast ds A [] blocked B empty_context [] 0 rel eq_refl eq_refl)
    as (ok & X & T & src & ty & proof). split; [exact ok|].
  assert (j : jump ds [] blocked (redex (EConst arg [])))
    by exact (@open_head ds [] core_reduce_nat_name [] [EConst arg []] fn eq_refl).
  assert (tail : route ds [] (redex (EConst arg [])) leaf 2).
  { eapply more with (h:=EConst arg []) (z:=leaf).
    - exact (VRTC_head (contract _) VRTC_rfl).
    - exact (@open_head ds [] arg [] [] leaf eq_refl).
    - reflexivity.
    - exact (@itinerary 0 _ VRTC_rfl). }
  destruct (@jump_equal ds tr A [] form cert 0 _ _ j X src) as (Z & mid & jz).
  destruct (@route_equal ds tr A [] form cert 0 _ _ _ tail Z mid) as (Y & dst & eq).
  pose proof (jz [] T I proof) as first.
  exists A,X,Y,T. exact (conj built (conj src (conj dst (conj ty
    (VDF_trans first (eq [] T I (VIsDefEq_refl_r first))))))).
Qed.

Print Assumptions installed.
Print Assumptions graded.
Print Assumptions contract.
Print Assumptions itinerary.
Print Assumptions chain_typed.
Print Assumptions hook_failure.
Print Assumptions hook_equation.
