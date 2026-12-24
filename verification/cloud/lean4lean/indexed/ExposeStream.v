(** Keep all successful predictions of ConvertStream. If ordinary
    synthesis fails on a value, try a second pass at the inference
    method's internal fuel. Retain the separate header check. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated PureMoreTrace CallReader LimitGate PrefixMatchRead
  PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream SingletonBridge
  BodyAdmission BodyStream ConvertSweep ConvertAdmission ConvertStream Expose ExposeTyping.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Stream.
Variable allow : name -> bool.
Variable budget : nat.

Definition value ds fuel s n ps ty e :=
  match primitive_lookup n with
  | Some _ => None
  | None =>
      match derive allow (Nat.pred fuel) ds ps (meet budget ds ps) empty_context e with
      | Some t => if fit budget ds ps ty t then Some (entry s n ps ty e :: ds) else None
      | _ => None
      end
  end.

Lemma value_step fuel ds tr A s n ps ty e candidate next :
  chunks ds -> certified ds tr A -> value ds fuel s n ps ty e = Some candidate ->
  admit fuel ds (submit s n ps ty e) = Accept next ->
  next = candidate /\ Extension ds tr next.
Proof.
  unfold value. intros formed old. destruct (primitive_lookup n) eqn:np; [discriminate|].
  destruct (derive _ _ _ _ _ _ e) as [t|] eqn:shape; [|discriminate].
  destruct (fit budget ds ps ty t) eqn:matches; [|discriminate].
  intros h ok. injection h as <-. destruct (returned np ok) as [free ->].
  split; [reflexivity|]. pose proof (proj1 (proj2 (recover old))) as rel.
  destruct (@ExposeTyping.typed ds tr A ps formed old allow (Nat.pred fuel) budget e
    empty_context [] t eq_refl I shape) as (x & T & ex & r & proof).
  destruct (cast formed old r proof matches) as [S [read_ty has]].
  set (v := semantic n (length ps) S x).
  pose proof (VEnvDeclsWF_to_VEnvWF (history old)) as wf.
  destruct (@entry_valid s A v wf has (proj1 (all_names rel n) free)) as [E [step sched]].
  exists (result_decl s v),E. split; [|apply constant_ok].
  constructor.
  - exact (entry_scan s n ex read_ty (parsed old)).
  - exact (VEnvDeclsWF_decl step (history old)).
  - exact (scheduled_declaration wf (safe old) step sched).
Qed.

Definition fallback ds a :=
  match a with
  | plain k (InputDefinition h n ps ty e InputSafe) => value ds k (definition h) n ps ty e
  | plain k (InputTheorem n ps ty e) => value ds k theorem n ps ty e
  | plain k (InputOpaque n ps ty e false) => value ds k opaque n ps ty e
  | _ => None
  end.

Definition propose ds a :=
  match ConvertStream.propose budget ds a with
  | Some mid => Some mid
  | None => fallback ds a
  end.

Fixpoint preflight ds actions :=
  match actions with
  | [] => Some ds
  | a::rest =>
      match propose ds a with
      | Some mid => preflight mid rest
      | None => None
      end
  end.

Lemma one ds tr A a candidate next :
  chunks ds -> certified ds tr A -> propose ds a = Some candidate -> perform ds a = Accept next ->
  next = candidate /\ Extension ds tr next.
Proof.
  intros formed old. unfold propose. destruct (ConvertStream.propose budget ds a) eqn:h.
  - intros r ok. injection r as <-. exact (ConvertStream.one formed old h ok).
  - destruct a as [|fuel input];[discriminate|].
    destruct input as [|hint n ps ty e []|n ps ty e|n ps ty e []|];try discriminate.
    + exact (@value_step fuel ds tr A (definition hint) n ps ty e _ _ formed old).
    + exact (@value_step fuel ds tr A theorem n ps ty e _ _ formed old).
    + exact (@value_step fuel ds tr A opaque n ps ty e _ _ formed old).
Qed.

Theorem retains ds actions out :
  ConvertStream.preflight budget ds actions = Some out -> preflight ds actions = Some out.
Proof.
  revert ds. induction actions as [|a rest ih];intro ds;[auto|].
  cbn [preflight ConvertStream.preflight]. unfold propose.
  destruct (ConvertStream.propose budget ds a);[apply ih|discriminate].
Qed.

Theorem sequence ds tr A actions candidate next :
  chunks ds -> certified ds tr A -> preflight ds actions = Some candidate -> process ds actions = Accept next ->
  next = candidate /\ exists more E, length more = length actions /\
    certified next (more ++ tr) E /\ (chunks ds -> chunks next).
Proof.
  revert ds tr A. induction actions as [|a rest ih]; intros ds tr A formed old ready ok.
  - injection ready as <-. injection ok as <-. split; [reflexivity|]. exists [],A. auto.
  - cbn [preflight] in ready.
    destruct (propose ds a) as [predicted|] eqn:p; [|discriminate].
    apply accepted_bind in ok as [mid [h k]].
    destruct (one formed old p h) as [-> [d [B [step preserve]]]].
    destruct (ih _ _ _ (preserve formed) step ready k) as [eq [tail [E [len [final keep]]]]].
    split; [exact eq|]. exists (tail ++ [d]), E. split.
    + rewrite length_app, len. cbn. apply Nat.add_1_r.
    + rewrite <- app_assoc. exact (conj final (fun x => keep (preserve x))).
Qed.

Theorem accepted actions candidate ds :
  preflight [] actions = Some candidate -> process [] actions = Accept ds ->
  ds = candidate /\ exists tr E, length tr = length actions /\ certified ds tr E /\
    chunks ds /\ rebuild ds = Some E /\ corresponds ds E /\ sound E.
Proof.
  intros ready ok.
  destruct (sequence nil_ok start ready ok) as [eq [tr [E [len [cert form]]]]].
  split; [exact eq|]. exists tr,E. rewrite app_nil_r in cert.
  exact (conj len (conj cert (conj (form nil_ok) (recover cert)))).
Qed.

Theorem batch k ds tr A inputs candidate next :
  chunks ds -> certified ds tr A -> preflight ds (map (plain k) inputs) = Some candidate ->
  check_declarations k ds inputs = Accept next ->
  next = candidate /\ exists more E, length more = length inputs /\
    certified next (more ++ tr) E /\ (chunks ds -> chunks next).
Proof.
  rewrite <- public_batch. intros formed old ready ok.
  pose proof (sequence formed old ready ok) as done. now rewrite length_map in done.
Qed.

End Stream.

Print Assumptions value_step.
Print Assumptions one.
Print Assumptions retains.
Print Assumptions sequence.
Print Assumptions accepted.
Print Assumptions batch.
