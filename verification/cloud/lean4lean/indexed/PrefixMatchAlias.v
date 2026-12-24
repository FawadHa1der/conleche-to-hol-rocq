(** A family of ordinary declarations composable with generated blocks.
    The type is the actual type returned by inference on a universe
    instance of an earlier constant. The submitted value is exactly
    that reference (or omitted for an assumption). *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated PureMoreTrace CallReader LimitGate PrefixMatchRead
  PrefixMatch PrefixMatchBridge PrefixMatchInst.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive style := assumption | definition (hint:reducibility_hints) | theorem | opaque.

Definition submit s n ps ty e :=
  match s with
  | assumption => InputAxiom n ps ty false
  | definition h => InputDefinition h n ps ty e InputSafe
  | theorem => InputTheorem n ps ty e
  | opaque => InputOpaque n ps ty e false
  end.

Definition entry s n ps ty e :=
  let new value kind hint := Build_declaration n ps ty value kind hint in
  match s with
  | assumption => new None DAssumption HintOpaque
  | definition h => new (Some e) DDefinition h
  | theorem => new (Some e) DTheorem HintOpaque
  | opaque => new (Some e) DOpaque HintOpaque
  end.

Definition result_decl s v :=
  match s with
  | assumption => VDAxiom (vdv_const v)
  | definition _ | theorem => VDDef v
  | opaque => VDOpaque v
  end.

Definition specialize_to fuel ds s n ps source us :=
  let e := EConst source us in
  Syntax.bind (infer fuel ds ps empty_context e)
    (fun ty => admit fuel ds (submit s n ps ty e)).

Lemma header_fresh fuel ds n ps ty :
  check_header fuel ds n ps ty = Accept tt -> find_decl n ds = None.
Proof. unfold check_header. destruct (find_decl n ds); [discriminate|reflexivity]. Qed.

Lemma returned fuel ds s n ps ty e next : primitive_lookup n = None ->
  admit fuel ds (submit s n ps ty e) = Accept next ->
  find_decl n ds = None /\ next = entry s n ps ty e :: ds.
Proof.
  intros np. destruct s; cbn [submit admit]; unfold checked_constant;
    try (destruct (name_mem n reserved_names); [discriminate|]);
    destruct (check_header fuel ds n ps ty) as [[]| |] eqn:h; try discriminate;
    cbn [Syntax.bind]; intro ok; split; try exact (header_fresh h).
  - now injection ok as <-.
  - apply accepted_bind in ok as [[] [_ ok]]. apply accepted_bind in ok as [[] [_ ok]].
    apply accepted_bind in ok as [primitive [p accepted]].
    destruct primitive.
    + destruct (@classify_primitive_metadata_requires_certificate _ _ _ _ _ _ _ p) as [bad _]. congruence.
    + now injection accepted as <-.
  - apply accepted_bind in ok as [[] [_ ok]]. apply accepted_bind in ok as [[] [_ ok]].
    now injection ok as <-.
  - apply accepted_bind in ok as [[] [_ ok]]. now injection ok as <-.
Qed.

Definition semantic n U T x := Build_VDefVal (Build_VConstVal (Build_VConstant U T) n) x.

Lemma entry_scan s n ps e ty x T ds tr :
  read ps 0 e = Some x -> read ps 0 ty = Some T -> scan ds = Some tr ->
  scan (entry s n ps ty e :: ds) =
    Some (result_decl s (semantic n (length ps) T x)::tr).
Proof.
  intros ex tt' st. destruct s; cbn [scan width entry decl_kind_of];
    unfold read_plain, signature; cbn [decl_name decl_type decl_params decl_value];
    rewrite tt', ?ex, st; reflexivity.
Qed.

Lemma entry_valid s A v : VEnvWF A -> VDefValWF A v ->
  venv_constants A (vdv_name v) = None ->
  exists E, VDeclWF A (result_decl s v) E /\ Scheduled A (result_decl s v).
Proof.
  intros wf ty free.
  assert (exists B, venv_add_const A (vdv_name v) (vdv_to_constant v) = Some B)
    as [B add] by (unfold venv_add_const; rewrite free; eexists;reflexivity).
  destruct s.
  - exists B. split; [exact (@VDeclWF_axiom A B _ (VDefValWF_to_VConstantWF wf ty) add)|exact I].
  - eexists. split; [exact (VDeclWF_def ty add)|exact I].
  - eexists. split; [exact (VDeclWF_def ty add)|exact I].
  - exists B. split; [exact (VDeclWF_opaque ty add)|exact I].
Qed.

Theorem reference fuel ds tr A s n ps source us next :
  certified ds tr A -> primitive_lookup n = None ->
  specialize_to fuel ds s n ps source us = Accept next ->
  exists v E, certified next (result_decl s v :: tr) E /\
    vdv_name v = n /\ VDefValWF A v /\
    ((forall d, In d ds -> ordinary d) ->
     (forall d, In d next -> ordinary d)).
Proof.
  intros old np h. apply accepted_bind in h as [ty [inf ok]].
  destruct (returned np ok) as [free ->].
  pose proof (proj1 (proj2 (recover old))) as rel.
  destruct (infer_constant rel inf) as [x [T [ex [t proof]]]].
  set (v := semantic n (length ps) T x).
  assert (val : VDefValWF A v) by exact (proof []).
  pose proof (VEnvDeclsWF_to_VEnvWF (history old)) as wf.
  destruct (@entry_valid s A v wf val (proj1 (all_names rel n) free)) as [E [step sched]].
  exists v,E. split.
  - constructor.
    + exact (entry_scan s n ex t (parsed old)).
    + exact (VEnvDeclsWF_decl step (history old)).
    + exact (scheduled_declaration wf (safe old) step sched).
  - split; [reflexivity|]. split; [exact val|].
    intros allowed d [<-|mem]; [destruct s;exact I|exact (allowed d mem)].
Qed.

Print Assumptions header_fresh.
Print Assumptions returned.
Print Assumptions entry_scan.
Print Assumptions entry_valid.
Print Assumptions reference.
