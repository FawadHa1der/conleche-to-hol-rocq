(** Every transparent head in a readable public history has its exact
    equation in that history. Replay alone suffices to instantiate it. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  Checker EnvDeclTheory InjectivityPreservation Declarations.
From Joint Require Import Generated CallReader LimitGate PrefixMatchReplay
  PrefixMatchRead PrefixMatch PrefixMatchInst PrefixMatchAlias PrefixMatchDelta.
From Grove Require SelectorPublic.
From FibreCheck Require Origin.
From Reach Require Import Boundary.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition recorded ds tr := forall d, In d ds -> transparent d ->
  exists v, read_plain d = Some (VDDef v) /\ In (VDDef v) tr.

Lemma plain_step d t : transparent d -> read_plain d = Some t ->
  exists v, t = VDDef v.
Proof.
  unfold transparent,read_plain. destruct (signature d); [|discriminate].
  destruct (decl_kind_of d), (decl_value d); try contradiction; try discriminate;
    destruct (read (decl_params d) 0 e); try discriminate;
    injection 2 as <-; eexists; reflexivity.
Qed.

Lemma prepend ds env : Forall (fun d=>width d=plain) ds ->
  (forall ts, scan env = Some ts -> recorded env ts) ->
  forall ts, scan (ds ++ env) = Some ts -> recorded (ds ++ env) ts.
Proof.
  intros ws base. induction ws as [|d ds wd ws ih]; [exact base|].
  intros ts. change (width d = plain) in wd. cbn [app scan]. rewrite wd.
  destruct (read_plain d) as [t|] eqn:r; [|discriminate].
  destruct (scan (ds++env)) as [us|] eqn:q; [|discriminate].
  injection 1 as <-. intros x [<-|mem] clear_x.
  - destruct (plain_step clear_x r) as [v ->]. exists v. auto using in_eq.
  - destruct (ih us eq_refl x mem clear_x) as (v&read_v&in_v).
    exists v. auto using in_cons.
Qed.

Theorem transparent_history ds : Origin.reachable ds ->
  forall tr, scan ds = Some tr -> recorded ds tr.
Proof.
  induction 1 as [|f prior rs out _ ih go|f prior ts cs rs out _ ih go].
  - intros tr _ d mem. contradiction.
  - destruct (SelectorPublic.rows go) as (ds&->&_&ws). exact (prepend ws ih).
  - intros tr p. destruct (generated_only go) as (d&tail&i&specs&ds&_&_&_&gen&_&->).
    destruct (cut gen p) as (opaque&_&v&us&_&q&->).
    intros x mem clear_x. apply in_app_iff in mem as [inside|old].
    + exact (False_rect _ ((proj1 (Forall_forall _ _)) opaque x inside clear_x)).
    + destruct (ih us q x old clear_x) as (w&r&inside).
      exists w. auto using in_cons.
Qed.

Theorem delta ds E ps n us y :
  Origin.reachable ds -> rebuild ds = Some E ->
  core_unfold ds ps (EConst n us) = Accept (Some y) ->
  exists ty X Y T, (forall g fuel, infer (S fuel) ds ps g (EConst n us) = Accept ty) /\
    read ps 0 (EConst n us) = Some X /\ read ps 0 y = Some Y /\ read ps 0 ty = Some T /\
    forall G, VIsDefEq E (length ps) G X Y T.
Proof.
  intros path rebuilt h. unfold rebuild in rebuilt.
  destruct (scan ds) as [tr|] eqn:p; [|discriminate].
  destruct (raw_delta h) as (d&body&ok&clear_d&val&->).
  pose proof (proj1 (get_iff _ _ _ _ _) ok) as [find [_ [arity chk]]].
  destruct (lookup find) as [mem ->].
  destruct (transparent_history path p mem clear_d) as (v&r&stored).
  destruct (concrete_body r) as (e&x&T&b&ex&tt'&->). rewrite val in b. injection b as <-.
  destruct (checks_read chk) as [ks a]. destruct (args_ok a) as [_ [len wf]].
  exists (instantiate_levels (decl_params d) us (decl_type d)), (VConst (decl_name d) ks),
    (vinstL ks x), (vinstL ks T).
  split.
  - intros g fuel. apply infer_iff. split; [apply Nat.lt_0_succ|]. exists d. auto.
  - split; [cbn [read]; now rewrite a|].
    split; [rewrite instantiate_levels_correct; exact (read_subst arity a ex)|].
    split; [rewrite instantiate_levels_correct; exact (read_subst arity a tt')|].
    intro G. set (v := semantic (decl_name d) (length (decl_params d)) T x).
    assert (df : venv_defeqs E (vdef_to_defeq v)).
    { apply (proj2 (proj2 (effects rebuilt) _)).
      apply in_flat_map. exists (VDDef v). split; [exact stored|left;reflexivity]. }
    assert (l : length ks = length (decl_params d)) by congruence.
    pose proof (@VDF_extra E (length ps) G _ ks df wf l) as eq.
    change (VIsDefEq E (length ps) G
      (VConst (decl_name d) (map (vlevel_inst ks) (vlevel_params (length (decl_params d)))))
      (vinstL ks x) (vinstL ks T)) in eq.
    now rewrite (map_vlevel_inst_params l) in eq.
Qed.

Print Assumptions plain_step.
Print Assumptions prepend.
Print Assumptions transparent_history.
Print Assumptions delta.
