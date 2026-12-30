(** Three ordinary, readable one-row extensions. The first tests the
    type of a constant. The last tests conversion inside an application. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping PatternConfluence EnvDeclTheory.
From Joint Require Import LimitGate PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchAlias MotiveDeclHistory.
From Grove Require SelectorPublic SelectorGate SelectorLocal SelectorReplay.
From FibreCheck Require Import Exposure Separation.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive probe := header | value | argument.
Definition request i :=
  match i with
  | header => InputAxiom NameAnon [] left_term false
  | value => InputOpaque NameAnon [] fibre prop_term false
  | argument => InputOpaque NameAnon [] fibre application false
  end.
Definition row i :=
  match i with
  | header => entry assumption NameAnon [] left_term prop_term
  | value => entry opaque NameAnon [] fibre prop_term
  | argument => entry opaque NameAnon [] fibre application
  end.
Definition decoded i :=
  match i with
  | header => VDAxiom (Build_VConstVal (Build_VConstant 0 L0) NameAnon)
  | value => VDOpaque (semantic NameAnon 0 P0 S0)
  | argument => VDOpaque (semantic NameAnon 0 P0 app0)
  end.
Definition output i := row i :: changed.

Theorem accepts i : check_declarations 8 changed [request i] = Accept (output i).
Proof. destruct i; reflexivity. Qed.

Theorem control i : check_declarations 8 block [request i] =
  Reject (match i with header => ExpectedSort | _ => TypeMismatch end).
Proof. destruct i; reflexivity. Qed.

Theorem readable i : scan (firstn 1 (output i)) = Some [decoded i].
Proof. destruct i; reflexivity. Qed.

Theorem invalid i : ~ SelectorLocal.obligation model (decoded i).
Proof.
  destruct i.
  - intros [t _]. exact (no_header t).
  - exact no_body.
  - intro h. exact (no_application (ex_intro _ P0 h)).
Qed.

Theorem failure i :
  scan (output i) = Some (decoded i :: trace) /\
  (exists F, rebuild (output i) = Some F /\ corresponds (output i) F) /\
  ~ certifiable (output i) /\ ~ realizable (output i).
Proof.
  pose proof (same_model DDefinition (Some replacement)) as old.
  change (certified changed trace model) in old.
  destruct (SelectorLocal.residual old (accepts i) (readable i))
    as (_&p&F&_&built&matchF&iff).
  assert (bad:~certifiable (output i)).
  { intro h. destruct (proj1 iff h) as [_ check]. exact (@invalid i (check model eq_refl)). }
  split; [exact p|]. split; [now exists F|]. split; [exact bad|].
  intro h. exact (bad (proj2 (proj1 (SelectorGate.batch old (accepts i))) h)).
Qed.

Theorem permanent i f rs ds :
  check_declarations f (output i) rs = Accept ds -> ~realizable ds.
Proof.
  intros run (ts&F&p&valid).
  destruct (SelectorPublic.rows run) as (ds'&->&_&ws).
  destruct (@SelectorReplay.previous (output i) ds' ws ts p) as (us&q&back).
  destruct (back F valid) as [A ok].
  apply (proj2 (proj2 (proj2 (failure i)))). now exists us,A.
Qed.

Print Assumptions accepts.
Print Assumptions control.
Print Assumptions readable.
Print Assumptions invalid.
Print Assumptions failure.
Print Assumptions permanent.
