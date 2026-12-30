(** The two-constructor reader records the family signature, but the
    evaluator can also inspect its kind and body. Keep the recursor,
    both constructors, every type and every name fixed. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import LimitDecl LimitTelescope LimitGate PrefixMatchRead
  PrefixMatch PrefixMatchBridge PrefixMatchInst PrefixMatchAlias.
From Joint Require SingletonBridge DualPrefix LimitProject.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition family_row kind body :=
  Build_declaration nameB [alpha] (decl_type indB) body kind HintOpaque.
Definition table kind body := [small;ctorL;ctorR;family_row kind body].
Definition trace := [VDInduct (LimitTelescope.decl VLZero)].
Definition model := LimitTelescope.env VLZero.

Theorem invisible kind body :
  map signature (table kind body) = map signature block /\
  LimitProject.project (table kind body) = LimitProject.project block /\
  scan (table kind body) = Some trace /\
  rules (table kind body) = rules block.
Proof. repeat split; reflexivity. Qed.

Theorem original : certified block trace model.
Proof.
  assert (go:run dual 2 [] [small] = Accept block) by reflexivity.
  destruct (PrefixMatchBridge.admitted start go) as (F&ok&add&_).
  change (venv_add_induct venv_empty (LimitTelescope.decl VLZero)=Some F) in add.
  rewrite LimitTelescope.added in add. injection add as <-. exact ok.
Qed.

Theorem same_model kind body : certified (table kind body) trace model.
Proof. constructor; [reflexivity|exact (history original)|exact (safe original)]. Qed.

Theorem agreement kind body :
  rebuild (table kind body) = Some model /\ corresponds (table kind body) model /\ SingletonBridge.sound model.
Proof. exact (recover (same_model kind body)). Qed.

Definition prop_term := ESort LZero.
Definition type_term := ESort (LSucc LZero).
Definition fibre := EApp (EConst nameB [LZero]) (selector LZero 1).
Definition left_term := EConst nameL [LZero].
Definition replacement := ELam NameAnon BDefault (eT u) type_term.
Definition changed := table DDefinition (Some replacement).
Definition application := EApp (ELam NameAnon BDefault fibre (EBVar 0)) prop_term.

Theorem contrast :
  Forall ordinary changed /\
  infer 8 block [] empty_context left_term = Accept fibre /\
  infer 8 changed [] empty_context left_term = Accept fibre /\
  whnf 8 block [] empty_context fibre = Accept fibre /\
  whnf 8 changed [] empty_context fibre = Accept type_term /\
  defeq 8 block [] empty_context type_term fibre = Accept false /\
  defeq 8 changed [] empty_context type_term fibre = Accept true.
Proof. split; [repeat constructor|repeat split; reflexivity]. Qed.

Theorem forced f prior proposals :
  admit_inductive f prior [indB] [ctorL;ctorR] proposals <> Accept (changed ++ prior).
Proof.
  intro go. destruct (DualPrefix.recursors_forced go) as (_&_&eq). discriminate eq.
Qed.

Print Assumptions invisible.
Print Assumptions original.
Print Assumptions same_model.
Print Assumptions agreement.
Print Assumptions contrast.
Print Assumptions forced.
