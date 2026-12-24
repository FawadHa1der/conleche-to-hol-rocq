(** Actual admission, including two definitions and an opaque declaration.
    The open index names a transparent alias. *)
From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge ExecutableIota CallReader
  PrefixMatchRead PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream
  BodyCalc BodyStream ConvertSweep ConvertGrade IndexedDecl IndexMismatch
  TypedIota OpenIotaHistory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition key := NameNum NameAnon 1301%N.
Definition link := NameNum NameAnon 1302%N.
Definition lock := NameNum NameAnon 1303%N.
Definition endo := EPi NameAnon BDefault Singleton.prop Singleton.prop.
Definition identity := ELam NameAnon BDefault Singleton.prop (EBVar 0).
Definition actions :=
  [generated (single Direct) 2 [recAt Direct true];
   plain 3 (InputDefinition HintAbbrev key [] endo identity InputSafe);
   plain 3 (InputDefinition HintAbbrev link [] endo (EConst key []) InputSafe);
   plain 3 (InputOpaque lock [] endo (EConst link []) false)].
Definition ds := match preflight [] actions with Some out => out | _ => [] end.
Definition def n := semantic n 0 (VForallE prop prop).
Definition suffix :=
  [VDOpaque (def lock (VConst link [])); VDDef (def link (VConst key []));
   VDDef (def key id_minor)].
Definition term := EApp (EConst link []) (EBVar 0).
Definition program := direct_test term (EBVar 0).
Definition local := push_binding empty_context Singleton.prop None.
Definition i := VApp (VConst link []) (VBVar 0).
Definition out := EApp (EApp
  (ELam Singleton.ix BDefault Singleton.prop
    (ELam Singleton.major BDefault (EApp Singleton.B (EBVar 0)) Singleton.prop)) term)
  (EApp Singleton.C (EBVar 0)).

Theorem checks :
  preflight [] actions = Some ds /\ process [] actions = Accept ds /\
  scan ds = Some (suffix ++ [first]) /\
  grade (meet 2 ds []) ds [] (bound_context local) program = Some out /\
  infer 12 ds [] local program = Accept out /\
  whnf 12 ds [] local program = Accept (EBVar 0) /\
  check_defeq 12 ds [] local program (EBVar 0) = Accept tt.
Proof. repeat split;reflexivity. Qed.

Theorem boundary :
  allowed suffix i /\ ~ allowed suffix (VApp (VConst lock []) (VBVar 0)).
Proof.
  split; [repeat split; discriminate|].
  intros [[h _] _]. exact (h eq_refl).
Qed.

Theorem typed :
  exists E T, rebuild ds = Some E /\ read [] 1 out = Some T /\
    invariant E (allowed suffix) /\
    VIsDefEq E 0 [prop] (test i (VBVar 0)) (VApp id_minor (VBVar 0)) T.
Proof.
  destruct checks as (ready & ran & shape & synth & _).
  destruct (BodyStream.accepted ready ran) as (_ & tr & E & _ & state & formed & built & _).
  rewrite (parsed state) in shape. injection shape as ->.
  pose proof (@admitted suffix ltac:(repeat constructor) E (PrefixMatchBridge.history state)) as inv.
  assert (ctx : VCtxWF E 0 [prop]) by
    exact (vctx_cons (G:=[]) I (VHasType_sort E 0 [] VLZero I)).
  destruct (@ConvertGrade.typed ds _ E [] formed state 2 program (bound_context local)
    [prop] out eq_refl ctx synth) as (X & T & r & t & ty).
  change (Some (test i (VBVar 0)) = Some X) in r. injection r as <-.
  assert (hg : Forall (allowed suffix) [prop]) by repeat constructor.
  assert (hp : allowed suffix (VBVar 0)) by repeat constructor.
  exists E,T. exact (conj built (conj t (conj inv
    (proj2 (computes inv ctx hg (proj1 boundary) hp ty))))).
Qed.

(** A function from propositions to propositions cannot be installed
    under a theorem header. *)
Theorem bad_role :
  process [] (firstn 2 actions ++ [plain 3 (InputTheorem link [] endo (EConst key []))]) =
  Reject MalformedDeclaration.
Proof. reflexivity. Qed.

Print Assumptions bad_role.
Print Assumptions checks.
Print Assumptions boundary.
Print Assumptions typed.
