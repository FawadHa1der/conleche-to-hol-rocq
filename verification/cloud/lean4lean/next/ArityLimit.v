(** A constraint on the source recursor itself. Its binder names need
    not coincide with generated names. Compare lengths of the two
    universe parameter lists to recover the gate's Boolean. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations InductiveUtils Inductive.
From Joint Require Import Generated Gate Eligible IndexGate GateTrace Reopen GateSpine Emitted WireArity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition increases d a :=
  Nat.eqb (length (decl_params a)) (S (length (decl_params d))).

Definition observed fuel env d c recs next a m t st ctx s :=
  exists i out,
  decl_kind_of d = DInductive i /\ next = out ++ env /\
  trace fuel env (decl_params d) (ind_num_params i)
    [Build_ind_spec d [c]] out st ctx s (increases d a) /\
  stats_types st = [t] /\ checked_spec t = Build_ind_spec d [c] /\
  recs = [a] /\ decl_kind_of a = DRecursor m /\
  decl_name a = rec_name (decl_name d) /\
  length (decl_params a) = arity (decl_params d) (increases d a) /\
  rec_num_indices m = length (checked_indices t).

Theorem arity_observed fuel env d c recs next :
  admit_inductive fuel env [d] [c] recs = Accept next ->
  exists a m t st ctx s, observed fuel env d c recs next a m t st ctx s.
Proof.
  intro ok. destruct (admit_one ok) as [i [out [kd [gen [_ output]]]]].
  destruct (generated_one gen)
    as (st & ctx & s & b & t & r & meta & rest & tr & one & same & eq & num & kind & nm & level & _ & idx & _).
  subst next out.
  destruct (wire_singleton ok kind nm num) as [a [m [single [ka [na [la ia]]]]]].
  rewrite level in la. rewrite nm in na. rewrite idx in ia.
  assert (bit:increases d a = b).
  { unfold increases. rewrite la. destruct b; cbn [arity].
    - apply Nat.eqb_refl.
    - apply Nat.eqb_neq. lia. }
  exists a,m,t,st,ctx,s,i,(r::rest). rewrite bit.
  exact (conj kd (conj eq_refl (conj tr (conj one (conj same (conj single
    (conj ka (conj na (conj la ia))))))))).
Qed.

(** In the zero-possible case, an extra universe parameter in an
    accepted proposal forces an injective count bound on data fields.
    The fields are those inferred in the compiler's actual context. *)
Theorem arity_gate fuel env d c recs next :
  direct_head d c ->
  admit_inductive fuel env [d] [c] recs = Accept next ->
  exists a m t st ctx s,
    observed fuel env d c recs next a m t st ctx s /\
    (((forall rho, 0 < level_eval rho (checked_level t)) /\ increases d a = true) \/
      (level_never_zero (checked_level t) = false /\
       exists ty xs body post i,
        apply_parameters (stats_params st) fuel ctx (decl_params d) s (decl_type c) = Accept ty /\
        open_telescope fuel fuel ctx (decl_params d) s ty = Accept (xs,body,post) /\
        valid_ind_app st body = Some i /\
        Forall (resolved fuel ctx (decl_params d) post) xs /\
        let data := filter (data_field fuel ctx (decl_params d) post) xs in
        (increases d a = true <-> incl (local_exprs data) (ind_app_indices st body)) /\
        (increases d a = true -> length data <= rec_num_indices m))).
Proof.
  intros raw ok. destruct (arity_observed ok) as [a [m [t [st [ctx [s h]]]]]].
  exists a,m,t,st,ctx,s. split; [exact h|].
  destruct h as [i [out [_ [_ [tr [one [same [_ [_ [_ [_ idx]]]]]]]]]]].
  destruct (level_never_zero (stats_result st)) eqn:l.
  - left. split.
    + apply never_zero_exact. rewrite <- (tr_result tr one). exact l.
    + pose proof (tr_gate tr) as g. unfold large_elimination in g. rewrite l in g. congruence.
  - right. split; [now rewrite <- (tr_result tr one)|].
    rewrite idx. exact (indexed_gate tr one same raw l).
Qed.

Print Assumptions arity_observed.
Print Assumptions arity_gate.
