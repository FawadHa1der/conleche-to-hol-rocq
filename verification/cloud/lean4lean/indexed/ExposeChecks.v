(** No axioms in this stream. The universe abbreviation Universe
    is needed to type the bound variable X as a domain. The dependent
    function abbreviation Arr must open before applying f to X. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import SingletonBridge PrefixMatch PrefixMatchBridge PrefixMatchAlias
  PrefixMatchStream BodyCalc BodyStream ConvertStream ConvertSweep
  Expose ExposeTyping ExposeStream.
Import ListNotations.

Definition nU := NameNum NameAnon 1100%N.
Definition nA := NameNum NameAnon 1101%N.
Definition nF := NameNum NameAnon 1102%N.
Definition pi := EPi NameAnon BDefault.
Definition lam := ELam NameAnon BDefault.
Definition Universe := EConst nU [].
Definition Arr := EConst nA [].
Definition one := LSucc LZero.
Definition poly := pi Universe (pi (EBVar 0) (EBVar 1)).
Definition level := LIMax one (LIMax LZero LZero).
Definition body := lam Arr (lam Universe (lam (EBVar 0)
  (EApp (EApp (EBVar 2) (EBVar 1)) (EBVar 0)))).
Definition header := pi Arr poly.
Definition decl n ty e := InputDefinition HintAbbrev n [] ty e InputSafe.
Definition inputs := [decl nU (ESort one) (ESort LZero);
  decl nA (ESort level) poly; decl nF header body].
Definition extend n ty e := entry (definition HintAbbrev) n [] ty e.
Definition initial := [extend nU (ESort one) (ESort LZero)].
Definition prefix := extend nA (ESort level) poly :: initial.
Definition output := extend nF header body :: prefix.
Definition allow n := name_mem n [nU;nA].

Theorem boundaries :
  (forall cmp, grade cmp initial [] [] poly = None) /\
  (forall cmp, grade cmp prefix [] [] body = None) /\
  derive allow 0 prefix [] core_alpha_eq empty_context body = None /\
  infer 1 prefix [] empty_context body = Decline OutOfFuel /\
  derive (fun n => name_eqb n nU) 4 prefix [] core_alpha_eq empty_context body = None /\
  preflight allow 1 [] [plain 5 (InputAxiom nU [] (ESort LZero) true)] = None.
Proof. repeat split;try intro;reflexivity. Qed.

Theorem shapes :
  derive allow 2 initial [] core_alpha_eq empty_context poly = Some (ESort level) /\
  derive allow 2 prefix [] core_alpha_eq empty_context body = Some header /\
  infer 3 prefix [] empty_context body = Accept header.
Proof. repeat split;reflexivity. Qed.

Theorem admitted :
  ConvertStream.preflight 1 [] (map (plain 4) inputs) = None /\
  preflight allow 1 [] (map (plain 4) inputs) = Some output /\
  check_declarations 4 [] inputs = Accept output /\
  exists tr E, length tr = 3 /\ certified output tr E /\ chunks output /\
    rebuild output = Some E /\ corresponds output E /\ sound E.
Proof.
  do 3 (split;[reflexivity|]).
  exact (proj2 (@ExposeStream.accepted allow 1 (map (plain 4) inputs) output output
    eq_refl eq_refl)).
Qed.

Theorem all_depths k :
  derive allow (S k) prefix [] core_alpha_eq empty_context body = Some header /\
  infer (S (S k)) prefix [] empty_context body = Accept header.
Proof.
  split; [reflexivity|exact (@Expose.fast allow k prefix [] body empty_context header eq_refl)].
Qed.

(** In addition to opening both abbreviations, this variant compares
    X with (lambda T : Universe, T) X underneath three binders. *)
Definition box := EApp (lam Universe (EBVar 0)) (EBVar 0).
Definition boxed := lam Arr (lam Universe (lam box
  (EApp (EApp (EBVar 2) (EBVar 1)) (EBVar 0)))).
Definition boxed_header := pi Arr (pi Universe (pi box (EBVar 1))).
Definition last := decl nF boxed_header boxed.
Definition full := firstn 2 inputs ++ [last].
Definition target := extend nF boxed_header boxed :: prefix.

Theorem combined :
  derive allow 7 prefix [] core_alpha_eq empty_context boxed = None /\
  derive allow 7 prefix [] (meet 1 prefix []) empty_context boxed = Some boxed_header /\
  infer 8 prefix [] empty_context boxed = Accept boxed_header /\
  preflight allow 0 [] (map (plain 8) full) = None /\
  preflight allow 1 [] (map (plain 8) full) = Some target /\
  check_declarations 8 [] full = Accept target /\
  exists tr E, length tr = 3 /\ certified target tr E /\ chunks target /\
    rebuild target = Some E /\ corresponds target E /\ sound E.
Proof.
  do 6 (split;[reflexivity|]).
  exact (proj2 (@ExposeStream.accepted allow 1 (map (plain 8) full) target target
    eq_refl eq_refl)).
Qed.

Print Assumptions boundaries.
Print Assumptions shapes.
Print Assumptions admitted.
Print Assumptions all_depths.
Print Assumptions combined.
