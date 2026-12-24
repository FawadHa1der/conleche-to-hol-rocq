(** Six concrete admissions. Specialize a constructor through a guarded
    universe, admit a different inductive family, then refer back to the
    polymorphic definition as a theorem at level one. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas Checker EnvDeclTheory.
From Joint Require Import CallReader Singleton SingletonBridge LimitDecl LimitGate
  PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge PrefixMatchInst
  PrefixMatchAlias PrefixMatchStream PrefixMatchDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition a1 := NameNum NameAnon 81%N.
Definition a2 := NameNum NameAnon 82%N.
Definition a3 := NameNum NameAnon 83%N.
Definition a4 := NameNum NameAnon 84%N.
Definition test fuel :=
 [block_in dual 2 [small];
  alias_in (definition HintAbbrev) fuel a1 [alpha] nameL [LIMax (LSucc u) u];
  block_in (single Direct) 2 [Singleton.recAt Direct true];
  alias_in theorem fuel a2 [] a1 [LSucc LZero];
  alias_in opaque fuel a3 [] a2 [];
  alias_in assumption fuel a4 [] a3 []].

Definition ds := match stream [] (test 2) with Accept out => out | _ => [] end.
Definition count {A:Type} (xs:option (list A)) := option_map (@length A) xs.

Theorem six fuel :
  stream [] (test fuel) =
    if 2 <=? fuel then Accept ds else Decline OutOfFuel.
Proof. destruct fuel as [|[|fuel]]; reflexivity. Qed.

Theorem checked :
  length ds = 11 /\ count (scan ds) = Some 6 /\ count (rules ds) = Some 5 /\
  exists tr E, certified ds tr E /\ chunks ds /\ rebuild ds = Some E /\
    corresponds ds E /\ sound E.
Proof.
  do 3 (split; [reflexivity|]).
  assert (ok : Forall supported (test 2)) by repeat constructor.
  destruct (@accepted _ ds ok (six 2)) as (tr & E & _ & good).
  exists tr,E. exact good.
Qed.

Definition the_ref := EConst a2 [].
Definition middle := EConst a1 [LSucc LZero].
Definition original := EConst nameL [LIMax (LSucc (LSucc LZero)) (LSucc LZero)].

Theorem two_steps :
  core_unfold ds [] the_ref = Accept (Some middle) /\
  core_unfold ds [] middle = Accept (Some original) /\
  core_unfold ds [] (EConst a3 []) = Accept None /\
  core_unfold ds [] (EConst a4 []) = Accept None /\
  infer 1 ds [] empty_context the_ref = infer 1 ds [] empty_context middle /\
  infer 1 ds [] empty_context middle = infer 1 ds [] empty_context original.
Proof. repeat split; reflexivity. Qed.

(** Distinct failure classes survive the wrapper. *)
Theorem controls :
  specialize_to 2 ds theorem a2 [] a1 [LZero] = Reject DuplicateDeclaration /\
  infer 1 ds [] empty_context (EConst a1 []) = Reject UniverseArity /\
  infer 1 ds [] empty_context (EConst a1 [u]) = Reject UnknownUniverse /\
  infer 1 ds [] empty_context (EConst a1 [LMVar alpha]) = Reject MetaVariable /\
  infer 0 ds [] empty_context (EConst a1 []) = Decline OutOfFuel /\
  scan [ctorL] = None /\ rebuild (LimitGate.block ++ ds) = None.
Proof. repeat split; reflexivity. Qed.

(** Even a complete signature and equation match cannot replace
    admission or the role check. This mutation is to raw metadata. *)
Definition unsafe :=
  Build_declaration nameL [alpha] (decl_type ctorL) None
    (DUnsafe (decl_kind_of ctorL)) HintOpaque.
Definition masked := [small;unsafe;ctorR;indB].

Theorem role_control :
  scan masked = scan LimitGate.block /\
  rebuild masked = Some (LimitTelescope.env VLZero) /\
  ~ Forall ordinary masked /\
  (forall fuel, infer (S fuel) masked [alpha] empty_context (EConst nameL [u]) =
      Reject MalformedDeclaration) /\
  VExprWF (LimitTelescope.env VLZero) 1 [] (L a).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intro h. exact (proj1 (Forall_forall _ _) h unsafe (or_intror (or_introl eq_refl))).
  - split; [intro;reflexivity|].
    eexists. exact (@VHasType_const (LimitTelescope.env VLZero) 1 [] nameL (vcv_const lVal) [a]
      eq_refl (vlevel_params_wf 1) eq_refl).
Qed.

Print Assumptions six.
Print Assumptions checked.
Print Assumptions two_steps.
Print Assumptions controls.
Print Assumptions role_control.
