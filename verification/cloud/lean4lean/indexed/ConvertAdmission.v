(** Conversion inside proposed terms and across the signature boundary.
    On the non-syntactic path, check the proposed signature separately
    before transporting the body to it. *)
From Stdlib Require Import List Bool.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import PureMoreTrace CallReader LimitGate PrefixMatchRead
  PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream
  ReadSubAlpha BodyCalc BodyTyping BodyAdmission ConvertSweep ConvertGrade.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Admission.
Variable k : nat.

Definition fit ds ps ty t :=
  expr_eqb t ty ||
  match grade (meet k ds ps) ds ps [] ty with
  | Some (ESort _) => meet k ds ps ty t
  | _ => false
  end.

Lemma cast ds tr A ps ty t X T :
  chunks ds -> certified ds tr A ->
  read ps 0 t = Some T -> VHasType A (length ps) [] X T -> fit ds ps ty t = true ->
  exists S, read ps 0 ty = Some S /\ VHasType A (length ps) [] X S.
Proof.
  intros formed state r proof ok. apply orb_true_iff in ok as [eq|check].
  - exists T. exact (conj (read_eqb r eq) proof).
  - destruct (grade (meet k ds ps) ds ps [] ty) as [[| | |u| | | | | | | |]|] eqn:g;
      try discriminate.
    destruct (@ConvertGrade.typed ds tr A ps formed state k ty [] [] _ eq_refl I g)
      as [S [U [s [p valid]]]].
    cbn [read] in p. destruct (vlevel_of_level ps u) as [v|]; [|discriminate].
    injection p as <-. exists S. split; [exact s|].
    exact (@transport ds tr A ps formed state k 0 [] ty t S T X I s r (ex_intro _ v valid) proof check).
Qed.

Lemma value_step fuel ds tr A s n ps ty e next inferred :
  chunks ds -> certified ds tr A -> primitive_lookup n = None ->
  grade (meet k ds ps) ds ps [] e = Some inferred -> fit ds ps ty inferred = true ->
  admit fuel ds (submit s n ps ty e) = Accept next -> Extension ds tr next.
Proof.
  intros formed old np shape eq ok. destruct (returned np ok) as [free ->].
  pose proof (proj1 (proj2 (recover old))) as rel.
  destruct (@ConvertGrade.typed ds tr A ps formed old k e [] [] _ eq_refl I shape)
    as [x [T [ex [t proof]]]].
  destruct (cast formed old t proof eq) as [S [read_ty has]].
  set (v := semantic n (length ps) S x).
  pose proof (VEnvDeclsWF_to_VEnvWF (history old)) as wf.
  destruct (@entry_valid s A v wf has (proj1 (all_names rel n) free)) as [E [step sched]].
  exists (result_decl s v),E. split; [|apply constant_ok].
  constructor.
  - exact (entry_scan s n ex read_ty (parsed old)).
  - exact (VEnvDeclsWF_decl step (history old)).
  - exact (scheduled_declaration wf (safe old) step sched).
Qed.

Lemma axiom_step fuel ds tr A n ps ty next u :
  chunks ds -> certified ds tr A -> primitive_lookup n = None ->
  grade (meet k ds ps) ds ps [] ty = Some (ESort u) ->
  admit fuel ds (submit assumption n ps ty ty) = Accept next ->
  Extension ds tr next.
Proof.
  intros formed old np shape ok. destruct (returned np ok) as [free ->].
  pose proof (proj1 (proj2 (recover old))) as rel.
  destruct (@ConvertGrade.typed ds tr A ps formed old k ty [] [] _ eq_refl I shape)
    as [T [U [t [r proof]]]].
  cbn [read] in r. destruct (vlevel_of_level ps u) as [v|]; [|discriminate].
  injection r as <-. pose proof (VEnvDeclsWF_to_VEnvWF (history old)) as wf.
  set (c := Build_VConstant (length ps) T).
  assert (valid : VConstantWF A c).
  { split; [now exists v|].
    destruct (VIsDefEq_closedN (VEnvWF_closed wf) proof (I : VCtxClosed [])) as [cl _].
    exact cl. }
  assert (exists E, venv_add_const A n c = Some E) as [E add].
  { unfold venv_add_const. rewrite (proj1 (all_names rel n) free). eexists; reflexivity. }
  pose proof (@VDeclWF_axiom A E (Build_VConstVal c n) valid add) as step.
  exists (VDAxiom (Build_VConstVal c n)), E. split; [|apply constant_ok].
  constructor.
  - exact (entry_scan assumption n t t (parsed old)).
  - exact (VEnvDeclsWF_decl step (history old)).
  - exact (scheduled_declaration wf (safe old) step I).
Qed.

Definition predict ds s n ps ty e :=
  match primitive_lookup n with
  | Some _ => None
  | None =>
    let valid :=
      match s with
      | assumption =>
          match grade (meet k ds ps) ds ps [] ty with Some (ESort _) => true | _ => false end
      | _ =>
          match grade (meet k ds ps) ds ps [] e with Some t => fit ds ps ty t | _ => false end
      end in
    if valid then Some (entry s n ps ty e :: ds) else None
  end.

Lemma predict_step fuel ds tr A s n ps ty e candidate next :
  chunks ds -> certified ds tr A -> predict ds s n ps ty e = Some candidate ->
  admit fuel ds (submit s n ps ty e) = Accept next ->
  next = candidate /\ Extension ds tr next.
Proof.
  unfold predict. destruct (primitive_lookup n) eqn:np; [discriminate|].
  intros formed old h ok. destruct (returned np ok) as [_ eq].
  destruct s.
  { destruct (grade (meet k ds ps) ds ps [] ty) as [[]|] eqn:shape; try discriminate.
    injection h as <-. split; [exact eq|].
    exact (@axiom_step fuel ds tr A n ps ty next _ formed old np shape ok). }
  all: destruct (grade (meet k ds ps) ds ps [] e) as [t|] eqn:shape; [|discriminate];
    destruct (fit ds ps ty t) eqn:matches; [|discriminate];
    injection h as <-; split; [exact eq|]; exact (value_step formed old np shape matches ok).
Qed.

(** Raw LeanPort input declarations. Unsupported, unsafe and partial
    forms have no prediction. The actual checker remains unchanged. *)
Definition forecast ds input :=
  match input with
  | InputAxiom n ps ty false => predict ds assumption n ps ty ty
  | InputDefinition h n ps ty e InputSafe => predict ds (definition h) n ps ty e
  | InputTheorem n ps ty e => predict ds theorem n ps ty e
  | InputOpaque n ps ty e false => predict ds opaque n ps ty e
  | _ => None
  end.

Theorem plain_step fuel ds tr A input candidate next :
  chunks ds -> certified ds tr A -> forecast ds input = Some candidate ->
  admit fuel ds input = Accept next ->
  next = candidate /\ Extension ds tr next.
Proof.
  intros formed old ready ok. destruct input as [n ps ty []|h n ps ty e []|n ps ty e|n ps ty e []|];
    try discriminate.
  - exact (@predict_step fuel ds tr A assumption n ps ty ty _ _ formed old ready ok).
  - exact (@predict_step fuel ds tr A (definition h) n ps ty e _ _ formed old ready ok).
  - exact (@predict_step fuel ds tr A theorem n ps ty e _ _ formed old ready ok).
  - exact (@predict_step fuel ds tr A opaque n ps ty e _ _ formed old ready ok).
Qed.

End Admission.

Print Assumptions cast.
Print Assumptions value_step.
Print Assumptions axiom_step.
Print Assumptions predict_step.
Print Assumptions plain_step.
