(** A bounded route through LeanPort lazy delta. Follow hint priority,
    unfold the selected sides, and pay for cheap reduction of each
    new head at the original predecessor depth. Do not invoke the
    comparison loop or the fallback conversion as an oracle. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax Checker EagerPolicy NatProbeDispatch.
From Joint Require Import PositiveCompare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition candidate e :=
  match e with EConst _ _ | EApp _ _ => true | _ => false end.

Lemma bypass rec k g t s : core_alpha_eq t s = false ->
  (candidate t || candidate s) = true ->
  core_quick rec k g t s = Accept None.
Proof.
  intros a h. unfold core_quick. rewrite a.
  apply orb_true_iff in h as [x|y].
  - destruct t;try discriminate;reflexivity.
  - destruct s;try discriminate;destruct t;reflexivity.
Qed.

Section Step.
Variables (rec:methods) (k:nat) (ds:environment) (ps:list name) (g:context).

Definition probes t s :=
  pair_probe_guard
    (nat_probe_head find_decl core_succ_name ds (core_spine t []))
    (nat_probe_head find_decl core_succ_name ds (core_spine s []))
    (fun _ => nat_probe_allowed (method_mode rec) t s).

Definition other t s :=
  match core_offset rec ds g t s, probes t s, core_reduce_native t, core_reduce_native s,
        core_delta_congruent rec k ds g t s, core_opposite_projection rec ds g t s with
  | Accept None, false, Accept None, Accept None, Accept false, Accept None => true
  | _,_,_,_,_,_ => false
  end.

Definition side (pick:bool) e := if pick then core_unfold ds ps e else Accept None.
Definition resume e x := match x with
  | Some a => whnf_core_method rec true g a
  | None => Accept e
  end.

Definition advance t s :=
  let '(left_side,right_side) := core_delta_sides ds t s in
  match side left_side t, side right_side s with
  | Accept None, Accept None => None
  | Accept x, Accept y =>
    match resume t x, resume s y with
    | Accept a, Accept b => Some (a,b)
    | _,_ => None
    end
  | _,_ => None
  end.

Fixpoint follow rounds t s :=
  match rounds with
  | 0 => false
  | S r =>
    if core_alpha_eq t s then true else
    (candidate t || candidate s) && other t s &&
    match advance t s with
    | Some (a,b) => follow r a b
    | None => false
    end
  end.

Lemma next r t s a b :
  core_alpha_eq t s = false -> (candidate t || candidate s) = true ->
  other t s = true -> advance t s = Some (a,b) ->
  core_lazy_delta (S r) rec k ds ps g t s = core_lazy_delta r rec k ds ps g a b.
Proof.
  intros alpha head pre step.
  cbn [core_lazy_delta]. rewrite (bypass _ _ _ alpha head).
  cbn [Syntax.bind]. fold (probes t s).
  unfold other in pre.
  destruct (core_offset _ _ _ _ _) as [[]| |];try discriminate.
  destruct (probes _ _);try discriminate.
  destruct (core_reduce_native t) as [[]| |];try discriminate.
  destruct (core_reduce_native s) as [[]| |];try discriminate.
  destruct (core_delta_congruent _ _ _ _ _ _) as [[]| |];try discriminate.
  destruct (core_opposite_projection _ _ _ _ _) as [[]| |];try discriminate.
  cbn [Syntax.bind]. unfold advance in step.
  destruct (core_delta_sides ds t s) as [l u].
  fold (side l t) (side u s).
  destruct (side l t) as [[x|]| |];try discriminate;
    destruct (side u s) as [[y|]| |];try discriminate;
    cbn [resume Syntax.bind] in *;
    try (destruct (whnf_core_method rec true g x);try discriminate);
    try (destruct (whnf_core_method rec true g y);try discriminate);
    now injection step as <- <-.
Qed.

Theorem follow_ok r : forall t s, follow r t s = true ->
  core_lazy_delta r rec k ds ps g t s = Accept (ConversionDone true).
Proof.
  induction r as [|r ih];[discriminate|]. intros t s.
  cbn [follow]. destruct (core_alpha_eq t s) eqn:alpha.
  - cbn [core_lazy_delta]. unfold core_quick. now rewrite alpha.
  - rewrite !andb_true_iff. intros [[head pre] step].
    destruct (advance t s) as [[a b]|] eqn:hit;[|discriminate].
    rewrite (next r alpha head pre hit). exact (ih a b step).
Qed.
End Step.

Definition via rec k ds ps g t s :=
  (candidate t || candidate s) && negb (core_is_true s) &&
  match core_proof_irrel rec k g t s with
  | Accept None =>
    match whnf_core_method rec true g t, whnf_core_method rec true g s with
    | Accept a, Accept b => follow rec k ds ps g (S k) a b
    | _,_ => false
    end
  | _ => false
  end.

Lemma via_ok rec k ds ps g t s :
  via (inference_only rec) k ds ps g t s = true ->
  defeq_step rec k ds ps g t s = Accept true.
Proof.
  unfold via. rewrite !andb_true_iff. intros [[app no] h].
  apply negb_true_iff in no. unfold defeq_step. destruct (core_alpha_eq t s) eqn:a.
  { unfold core_quick. now rewrite a. }
  rewrite (bypass _ _ _ a app). unfold core_true_shortcut. rewrite no.
  cbn [andb Syntax.bind].
  destruct (core_proof_irrel _ _ _ _ _) as [[]| |];try discriminate.
  destruct (whnf_core_method _ _ _ t);try discriminate.
  destruct (whnf_core_method _ _ _ s);try discriminate.
  cbn [Syntax.bind]. now rewrite (follow_ok h).
Qed.

Fixpoint route mode k ds ps g t s :=
  match k with
  | 0 => false
  | S j =>
    if core_alpha_eq t s then true else
    match t,s with
    | EPi _ _ a b, EPi _ _ c d | ELam _ _ a b, ELam _ _ c d =>
        route mode j ds ps g a c &&
        route mode j ds ps (push_binding g a None) b d
    | _,_ => via (inference_only (checker_mode mode j ds ps)) j ds ps g t s
    end
  end.

Theorem route_ok mode k ds ps : forall g t s,
  route mode k ds ps g t s = true ->
  defeq_method (checker_mode mode k ds ps) g t s = Accept true.
Proof.
  induction k as [|k ih];[discriminate|]. intros g t s.
  change (route mode (S k) ds ps g t s = true -> defeq_step (checker_mode mode k ds ps) k ds ps g t s = Accept true).
  cbn [route]. destruct (core_alpha_eq t s) eqn:a.
  { unfold defeq_step,core_quick. now rewrite a. }
  intros h. destruct t,s;try exact (via_ok h);
    apply andb_true_iff in h as [p q]; unfold defeq_step,core_quick;
    rewrite a;cbn [inference_only defeq_method];rewrite (ih _ _ _ p);
    cbn [Syntax.bind]; now rewrite (ih _ _ _ q).
Qed.

Lemma embeds rec k ds ps g t s :
  cheap rec k g t s = true -> via rec k ds ps g t s = true.
Proof.
  unfold cheap,via. rewrite !andb_true_iff. intros [[head tr] h].
  split.
  - split;[|exact tr]. apply orb_true_iff in head as [a|b].
    + destruct t;try discriminate;reflexivity.
    + destruct s;try discriminate;now rewrite orb_true_r.
  - destruct (core_proof_irrel _ _ _ _ _) as [[]| |];try discriminate.
    destruct (whnf_core_method _ _ _ t);try discriminate.
    destruct (whnf_core_method _ _ _ s);try discriminate.
    cbn [follow]. now rewrite h.
Qed.

Theorem extends mode k ds ps : forall g t s,
  PositiveCompare.route mode k ds ps g t s = true -> route mode k ds ps g t s = true.
Proof.
  induction k as [|k ih];[discriminate|]. intros g t s.
  cbn [route PositiveCompare.route].
  destruct (core_alpha_eq t s);[reflexivity|].
  intros h. destruct t,s;try exact (embeds ds ps h);
    apply andb_true_iff in h as [p q];apply andb_true_iff;
    exact (conj (ih _ _ _ p) (ih _ _ _ q)).
Qed.

Print Assumptions bypass.
Print Assumptions next.
Print Assumptions follow_ok.
Print Assumptions via_ok.
Print Assumptions route_ok.
Print Assumptions embeds.
Print Assumptions extends.
