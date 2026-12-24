(** The computed filter handles genuinely hidden sorts. The two
    declarations X : Universe and a : X are explicit input axioms.
    Later theorem, opaque and safe definitions depend on them. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel EnvDeclTheory.
From Joint Require Import SingletonBridge PrefixMatch PrefixMatchBridge PrefixMatchAlias
  PrefixMatchStream BodyStream BodyChecks RunHeadGate ExposeStream ExposeChecks AutoGate
  AutoInfer AutoAdmit AutoBatch.
Import ListNotations.

Definition xn := NameNum NameAnon 1201%N.
Definition an := NameNum NameAnon 1202%N.
Definition tn := NameNum NameAnon 1203%N.
Definition oname := NameNum NameAnon 1204%N.
Definition dn := NameNum NameAnon 1205%N.
Definition X := EConst xn [].
Definition additions := [
  InputAxiom xn [] Universe false;
  InputAxiom an [] X false;
  InputTheorem tn [] X (EConst an []);
  InputOpaque oname [] X (EConst tn []) false;
  decl dn X (EConst oname [])].
Definition history := inputs ++ additions.
Definition ds := extend dn X (EConst oname []) ::
  entry opaque oname [] X (EConst tn []) ::
  entry theorem tn [] X (EConst an []) ::
  entry assumption an [] X X ::
  entry assumption xn [] Universe Universe :: output.

Theorem example :
  ExposeStream.preflight allow 2 [] (map (plain 4) history) = None /\
  prepare 2 [] history = Some ds /\
  check_declarations 4 [] history = Accept ds /\
  chunks ds /\ exists tr E, length tr = 8 /\
    certified ds tr E /\ rebuild ds = Some E /\ corresponds ds E /\ sound E.
Proof.
  split;[reflexivity|]. split;[reflexivity|].
  exact (@from_empty 2 history ds eq_refl).
Qed.

Theorem limits :
  prepare 2 [] (history ++ [decl dn X (EConst oname [])]) = None /\
  check_declarations 4 ds [decl dn X (EConst oname [])] = Reject DuplicateDeclaration /\
  prepare 2 ds [InputAxiom dn [] Universe true] = None /\
  prepare 6 [] full = None /\ check_declarations 8 [] full = Accept target.
Proof. repeat split;reflexivity. Qed.

(** An automatic filter accepts the earlier mixed beta/delta example,
    but no filter admits the reachable applied recursor. *)
Theorem mixed :
  covered (maximal BodyChecks.ds) RunHeadGate.source = true /\
  (forall p, gate p BodyChecks.ds active = false).
Proof.
  split;[reflexivity|]. intro p. destruct (gate p BodyChecks.ds active) eqn:h;[|reflexivity].
  pose proof (proj2 (optimal BodyChecks.ds active) (ex_intro _ p h)) as bad.
  discriminate bad.
Qed.

Print Assumptions example.
Print Assumptions limits.
Print Assumptions mixed.
