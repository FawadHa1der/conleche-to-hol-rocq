(** A constructor specialized through an earlier polymorphic definition,
    followed by a proof using two dependent applications of identity.
    All declarations have independently supplied headers. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import CallReader Singleton SingletonBridge LimitDecl LimitGate
  PrefixMatchRead PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream
  PrefixMatchDelta BodyCalc BodyTyping BodyAdmission BodyStream.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition pname := NameNum NameAnon 91%N.
Definition proofname := NameNum NameAnon 92%N.
Definition idname := NameNum NameAnon 93%N.
Definition specialized := NameNum NameAnon 94%N.
Definition hidden := NameNum NameAnon 95%N.
Definition p v := EConst pname [v].
Definition target v := EApp Singleton.B (p v).
Definition make v := EApp C (p v).
Definition value v := EConst proofname [v].
Definition why v := EApp (EApp (EConst idname [LZero]) (target v)) (value v).
Definition one := LSucc LZero.
Definition declare n ps ty e := InputDefinition HintAbbrev n ps ty e InputSafe.

Definition pbody := appB (selector u 1).
Definition base := declare pname [alpha] prop pbody.
Definition ident := ELam NameAnon BDefault (ESort u)
  (ELam NameAnon BDefault (EBVar 0) (EBVar 0)).
Definition idtype := EPi pname BDefault (ESort u) (EPi proofname BDefault (EBVar 0) (EBVar 1)).
Definition rest :=
  [declare proofname [alpha] (target u) (make u);
   declare idname [alpha] idtype ident;
   InputTheorem specialized [] (target one) (why one);
   InputOpaque hidden [] (target one) (EConst specialized []) false].
Definition head k :=
  [generated dual 2 [small]; plain k base;
   generated (single Direct) 2 [Singleton.recAt Direct true]].
Definition test k := head k ++ map (plain k) rest.
Definition result_of actions := match preflight [] actions with Some ds => ds | _ => [] end.
Definition first := result_of (head 2).
Definition ds := result_of (test 2).

Theorem ran :
  preflight [] (test 2) = Some ds /\ process [] (head 2) = Accept first /\
  check_declarations 2 first rest = Accept ds /\ process [] (test 2) = Accept ds.
Proof. repeat split; reflexivity. Qed.

Theorem all_fuels k :
  process [] (test k) = if 2 <=? k then Accept ds else Decline OutOfFuel.
Proof. destruct k as [|[|k]]; reflexivity. Qed.

Definition count {A:Type} (xs:option (list A)) := option_map (@length A) xs.

Theorem checked :
  length ds = 12 /\ count (scan ds) = Some 7 /\ count (rules ds) = Some 7 /\
  exists tr E, length tr = 7 /\ certified ds tr E /\ chunks ds /\
    rebuild ds = Some E /\ corresponds ds E /\ sound E.
Proof.
  do 3 (split; [reflexivity|]).
  destruct ran as [p [_ [_ ok]]]. exact (proj2 (BodyStream.accepted p ok)).
Qed.

Theorem dependent_substitution :
  grade core_alpha_eq first [alpha] [] (make u) = Some (target u) /\
  grade core_alpha_eq ds [] [] (why one) = Some (target one) /\
  infer 2 ds [] empty_context (why one) = Accept (target one) /\
  core_unfold ds [] (value one) = Accept (Some (make one)) /\
  core_unfold ds [] (EConst specialized []) = Accept (Some (why one)) /\
  core_unfold ds [] (EConst hidden []) = Accept None.
Proof. repeat split; reflexivity. Qed.

Theorem application_equation :
  exists E X Y T, rebuild ds = Some E /\
    read [] 0 (value one) = Some X /\ read [] 0 (make one) = Some Y /\
    read [] 0 (target one) = Some T /\
    forall G, VIsDefEq E 0 G X Y T.
Proof.
  destruct checked as (_ & _ & _ & tr & E & _ & cert & formed & rebuilt & _).
  destruct dependent_substitution as [_ [_ [_ [h _]]]].
  destruct (delta formed cert h) as (ty & X & Y & T & inf & rx & ry & rt & eq).
  assert (fixed : infer 1 ds [] empty_context (value one) = Accept (target one))
    by reflexivity.
  unfold value in fixed. rewrite (inf empty_context 0) in fixed. injection fixed as ->.
  exists E,X,Y,T. exact (conj rebuilt (conj rx (conj ry (conj rt eq)))).
Qed.

Definition fresh := NameNum NameAnon 96%N.
Definition badarg := EApp C (value one).
Definition wrong := declare fresh [] (target one) badarg.
Definition duplicate := declare pname [alpha] prop pbody.

Theorem controls :
  grade expr_eqb ds [] [] badarg = None /\ forecast ds wrong = None /\
  infer 4 ds [] empty_context badarg = Decline OutOfFuel /\
  infer 5 ds [] empty_context badarg = Reject TypeMismatch /\
  admit 5 ds wrong = Reject TypeMismatch /\
  (exists proposed, forecast ds duplicate = Some proposed) /\
  admit 2 ds duplicate = Reject DuplicateDeclaration.
Proof. repeat split; try reflexivity. eexists;reflexivity. Qed.

(** The raw metadata is mutated in an otherwise matching prefix. *)
Definition unsafe := Build_declaration pname [alpha] prop (Some pbody)
  (DUnsafe DDefinition) HintAbbrev.
Definition masked := Singleton.block Direct ++ unsafe :: LimitGate.block.

Theorem role_control :
  map signature first = map signature masked /\
  scan masked = None /\ grade expr_eqb masked [alpha] [] (make u) = None /\
  infer 2 masked [alpha] empty_context (make u) = Reject MalformedDeclaration.
Proof. repeat split; reflexivity. Qed.

(** Alpha consumes 257 nodes on the identical domain. The public
    comparison can descend one layer, leaving 255 nodes. *)
Fixpoint chain n :=
  match n with 0 => prop | S k => EPi NameAnon BDefault prop (chain k) end.
Definition wide := chain 128.
Definition beyond := ELam NameAnon BDefault wide
  (EApp (ELam NameAnon BDefault wide (EBVar 0)) (EBVar 0)).
Definition expected := EPi NameAnon BDefault wide wide.

Theorem alpha_budget :
  core_alpha_eq wide wide = false /\
  grade core_alpha_eq [] [] [] beyond = None /\
  grade expr_eqb [] [] [] beyond = Some expected /\
  infer 2 [] [] empty_context beyond = Decline OutOfFuel /\
  infer 3 [] [] empty_context beyond = Accept expected.
Proof. repeat split; reflexivity. Qed.

Theorem beyond_typed :
  exists x T, read [] 0 beyond = Some x /\ read [] 0 expected = Some T /\
    VHasType venv_empty 0 [] x T.
Proof.
  destruct alpha_budget as [_ [_ [grade_ok [_ ok]]]].
  exact (@infer_checked [] venv_empty [] beyond expected empty_context [] 3
    (proj1 (proj2 (recover start))) eq_refl (ex_intro _ _ grade_ok) ok).
Qed.

(** Even the unbounded syntactic pass misses an application of
    definitional equality. The declared proposition unfolds to the
    actual type of the left constructor. *)
Definition convertible := InputTheorem fresh [alpha] (p u) (EConst nameL [u]).
Theorem delta_gap :
  forecast ds convertible = None /\
  admit 2 ds convertible = Decline OutOfFuel /\
  admit 3 ds convertible =
    Accept (entry theorem fresh [alpha] (p u) (EConst nameL [u]) :: ds).
Proof. repeat split; reflexivity. Qed.

Print Assumptions ran.
Print Assumptions all_fuels.
Print Assumptions checked.
Print Assumptions dependent_substitution.
Print Assumptions application_equation.
Print Assumptions controls.
Print Assumptions role_control.
Print Assumptions alpha_budget.
Print Assumptions beyond_typed.
Print Assumptions delta_gap.
