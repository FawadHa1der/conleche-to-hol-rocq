(** Observe the number of universe parameters on the generated
    recursor. The count gives the gate bit even if the proposed wire
    declaration uses a different name for the elimination level. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations InductiveUtils Inductive.
From Joint Require Import Generated GateTrace IndexGate GateSpine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition arity ps (b:bool) := if b then S (length (ps:list name)) else length ps.

Lemma one_motive t st level start motives later :
  build_motives [t] st level start = (motives,later) ->
  exists m, motives = [m] /\ motive_type_info m = t.
Proof. intro h. injection h as <- _. eexists; now split. Qed.

Lemma one_recursor st m ms ps k ds :
  build_recursors [m] 0 st ps [m] ms k = Accept ds ->
  exists r meta, ds = [r] /\ decl_kind_of r = DRecursor meta /\
    decl_name r = rec_name (owner (motive_type_info m)) /\
    decl_params r = ps /\
    rec_num_params meta = length (stats_params st) /\
    rec_num_indices meta = length (checked_indices (motive_type_info m)) /\
    rec_num_motives meta = 1.
Proof.
  cbn [build_recursors]. intro h.
  apply accepted_bind in h as [r [step out]].
  cbn [bind] in out. injection out as <-. unfold build_recursor in step.
  apply accepted_bind in step as [rules [_ eq]]. injection eq as <-.
  do 2 eexists; repeat split; reflexivity.
Qed.

(** Refine GateTrace.derive_gate by retaining the motive and output of
    build_recursors before the concatenation of generated declarations. *)
Theorem generated_one fuel env ps np d c out :
  derive_inductive fuel env ps np [Build_ind_spec d [c]] = Accept out ->
  exists st ctx s b t r meta rest,
    trace fuel env ps np [Build_ind_spec d [c]] out st ctx s b /\
    stats_types st = [t] /\ checked_spec t = Build_ind_spec d [c] /\
    out = r :: rest /\ length rest = 2 /\ decl_kind_of r = DRecursor meta /\
    decl_name r = rec_name (decl_name d) /\ length (decl_params r) = arity ps b /\
    rec_num_params meta = np /\ rec_num_indices meta = length (checked_indices t) /\
    rec_num_motives meta = 1.
Proof.
  intro ok. pose proof ok as h. unfold derive_inductive in h.
  apply accepted_bind in h as [[] [unique h]].
  do 3 (apply accepted_bind in h as [[] [_ h]]).
  apply accepted_bind in h as [[[params body] pend] [op h]].
  apply accepted_bind in h as [[ts mid] [types h]].
  destruct (types_count types) as [original n1].
  destruct ts as [|t [|t' ts]]; try discriminate.
  pose proof original as same. injection same as same.
  apply accepted_bind in h as [[cs s] [constructors h]].
  apply accepted_bind in h as [b [gate h]].
  do 2 (apply accepted_bind in h as [? [_ h]]).
  match type of h with context [build_motives ?a ?z ?e ?r] =>
    destruct (build_motives a z e r) as [motives later] eqn:made end.
  destruct (one_motive made) as [m [-> info]].
  apply accepted_bind in h as [[minors finish] [_ h]].
  apply accepted_bind in h as [recs [built h]].
  injection h as output.
  pose proof (params_numbered op) as numbered_params.
  pose proof (parameters_length op) as len.
  pose proof (proj2 numbered_params) as n0.
  cbn [initial_ind_state ist_next] in n0.
  pose proof (all_count constructors) as n2.
  assert (just : spec_ctors (checked_spec t) = [c]) by now rewrite same.
  destruct (original_opening just constructors) as [dc [ty [xs [result [i [ctor_eq _]]]]]].
  destruct (one_recursor built) as [r [meta [rec_eq [kind [nm [ups [terms [indices count]]]]]]]].
  match type of gate with large_elimination _ ?ctx _ ?st _ = _ =>
    exists st,ctx,s,b,t,r,meta,(cs ++ headers st) end.
  split.
  - constructor.
    + exact ok.
    + exact (required unique).
    + exact original.
    + intros u us e. injection e as <- <-. reflexivity.
    + exact len.
    + cbn [stats_state stats_types]. lia.
    + exists (Build_ind_spec d [c]),[],body,pend.
      split; [reflexivity|]. split; [exact op|]. split; [exact types|].
      split; [exact numbered_params|cbn [stats_state]; lia].
    + exists cs,recs. split; [exact constructors|]. split; [reflexivity|].
      split; [exact (eq_sym output)|exact n2].
    + exact gate.
  - rewrite info in nm,indices. unfold owner in nm. rewrite same in nm.
    split; [reflexivity|]. split; [assumption|].
    split; [rewrite <- output, rec_eq; reflexivity|].
    split; [rewrite ctor_eq; reflexivity|].
    split; [assumption|]. split; [exact nm|]. split.
    + rewrite ups. destruct b; reflexivity.
    + rewrite terms. exact (conj len (conj indices count)).
Qed.

Print Assumptions one_motive.
Print Assumptions one_recursor.
Print Assumptions generated_one.
