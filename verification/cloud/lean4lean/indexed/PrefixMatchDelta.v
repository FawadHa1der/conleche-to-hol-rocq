(** Relate executable unfolding directly to a recorded equation, at
    arbitrary universes and exactly the type returned by inference.
    This is the bare constant case of core_unfold. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas Checker EnvDeclTheory InjectivityPreservation.
From Joint Require Import CallReader LimitGate PrefixMatchReplay PrefixMatchRead
  PrefixMatch PrefixMatchBridge PrefixMatchInst PrefixMatchAlias PrefixMatchStream.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition transparent d :=
  match decl_kind_of d with DDefinition | DTheorem | DPrimitive _ => True | _ => False end.

Lemma block_opaque f d : In d (issued f) -> ~ transparent d.
Proof.
  destruct f as [[]|]; intros h;
    repeat (destruct h as [<-|h]; [exact (fun x => x)|]); contradiction.
Qed.

Lemma block_read f ds :
  scan (issued f ++ ds) = join (Some (VDInduct (projected f))) (scan ds).
Proof. destruct f as [[]|]; reflexivity. Qed.

Lemma transparent_rule ds d : chunks ds -> transparent d ->
  forall tr, scan ds = Some tr -> In d ds ->
  exists v, read_plain d = Some (VDDef v) /\ In (VDDef v) tr.
Proof.
  intros formed clear_d. induction formed as [|f ds _ ih|ds s n ps ty e _ ih]; intros tr ok mem.
  - contradiction.
  - apply in_app_iff in mem as [here|old].
    + exact (False_rect _ (block_opaque here clear_d)).
    + rewrite block_read in ok. destruct (scan ds) as [ts|]; [|discriminate].
      injection ok as <-. destruct (ih _ eq_refl old) as [v [a b]]. exists v. auto using in_cons.
  - assert (plain_size : width (entry s n ps ty e) = plain) by (destruct s; reflexivity).
    cbn [scan] in ok. rewrite plain_size in ok.
    destruct (read_plain (entry s n ps ty e)) as [v|] eqn:r; [|discriminate].
    destruct (scan ds) as [ts|]; [|discriminate]. injection ok as <-.
    destruct mem as [<-|old].
    + assert (exists body, v = VDDef body) as [body ->].
      { destruct s; try contradiction; unfold read_plain in r;
          destruct (signature _) as [cv|]; try discriminate;
          cbn [entry decl_kind_of decl_value decl_params] in r;
          destruct (read ps 0 e); try discriminate; injection r as <-; eexists; reflexivity. }
      exists body. auto using in_eq.
    + destruct (ih _ eq_refl old) as [u [a b]]. exists u. auto using in_cons.
Qed.

Lemma concrete_body d v : read_plain d = Some (VDDef v) ->
  exists body x T, decl_value d = Some body /\
    read (decl_params d) 0 body = Some x /\
    read (decl_params d) 0 (decl_type d) = Some T /\
    v = semantic (decl_name d) (length (decl_params d)) T x.
Proof.
  unfold read_plain,signature.
  destruct (read (decl_params d) 0 (decl_type d)) as [T|]; [|discriminate].
  destruct (decl_kind_of d), (decl_value d) as [e|]; try discriminate;
    destruct (read (decl_params d) 0 e) eqn:r; try discriminate;
    injection 1 as <-; do 3 eexists; repeat split; exact r.
Qed.

Lemma raw_delta ds ps n us y :
  core_unfold ds ps (EConst n us) = Accept (Some y) ->
  exists d body, get_constant ds ps n us = Accept d /\ transparent d /\
    decl_value d = Some body /\ y = instantiate_levels (decl_params d) us body.
Proof.
  unfold core_unfold. cbn [core_spine].
  destruct (get_constant ds ps n us) as [d| |] eqn:g; [|discriminate|discriminate].
  cbn [Syntax.bind]. destruct (decl_kind_of d) eqn:k; try discriminate;
    destruct (decl_value d) eqn:b; try discriminate;
    injection 1 as <-; exists d,e; unfold transparent; rewrite k; auto.
Qed.

Theorem delta ds tr A ps n us y :
  chunks ds -> certified ds tr A ->
  core_unfold ds ps (EConst n us) = Accept (Some y) ->
  exists ty X Y T, (forall g fuel, infer (S fuel) ds ps g (EConst n us) = Accept ty) /\
    read ps 0 (EConst n us) = Some X /\ read ps 0 y = Some Y /\ read ps 0 ty = Some T /\
    forall G, VIsDefEq A (length ps) G X Y T.
Proof.
  intros formed state h.
  destruct (raw_delta h) as (d & body & ok & clear_d & val & ->).
  pose proof (proj1 (get_iff _ _ _ _ _) ok) as [find [_ [arity chk]]].
  destruct (lookup find) as [mem ->].
  destruct (transparent_rule formed clear_d (parsed state) mem) as [v [r stored]].
  destruct (concrete_body r) as (e & x & T & b & ex & tt' & ->). rewrite val in b. injection b as <-.
  destruct (checks_read chk) as [ks a]. destruct (args_ok a) as [_ [len wf]].
  exists (instantiate_levels (decl_params d) us (decl_type d)), (VConst (decl_name d) ks),
    (vinstL ks x), (vinstL ks T).
  split.
  - intros g fuel. apply infer_iff. split; [apply Nat.lt_0_succ|]. exists d. auto.
  - split; [cbn [read];now rewrite a|].
    split; [rewrite instantiate_levels_correct; exact (read_subst arity a ex)|].
    split; [rewrite instantiate_levels_correct; exact (read_subst arity a tt')|].
    intro G. set (v := semantic (decl_name d) (length (decl_params d)) T x).
    assert (df : venv_defeqs A (vdef_to_defeq v)).
    { apply (proj2 (proj2 (effects (reconstruct (history state))) _)).
      apply in_flat_map. exists (VDDef v). split; [exact stored|left;reflexivity]. }
    assert (l : length ks = length (decl_params d)) by congruence.
    pose proof (@VDF_extra A (length ps) G _ ks df wf l) as eq.
    change (VIsDefEq A (length ps) G
      (VConst (decl_name d) (map (vlevel_inst ks) (vlevel_params (length (decl_params d)))))
      (vinstL ks x) (vinstL ks T)) in eq.
    now rewrite (map_vlevel_inst_params l) in eq.
Qed.

Print Assumptions block_opaque.
Print Assumptions block_read.
Print Assumptions transparent_rule.
Print Assumptions concrete_body.
Print Assumptions raw_delta.
Print Assumptions delta.
