(* SPDX-License-Identifier: Apache-2.0
   Replay a certified extension in a different environment. Constants
   match pointwise and the theories agree on the very same terms. Delta
   steps are replayed, derived rules skipped, and finite alias graphs can
   be replaced by acyclic stars. All three operations permit further
   extensions, even when new declarations depend on earlier conversions. *)
From Joint Require Import StratTrace PullTrace PureMoreTransport
  PureMoreSchedule PureMoreTrace PureMoreGraph PureMoreAliases.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Agree (E P : VEnv) : Prop :=
  (forall x, venv_constants E x = venv_constants P x) /\ SameTheory E P.

Record Replay (E : VEnv) : Prop := {
  replay_wf : VEnvWF E;
  replay_pure : exists P, Agree E P /\ VEnvPureWF P
}.

Lemma agree_trans E F H :
  Agree E F -> Agree F H -> Agree E H.
Proof.
  intros [a [ab ba]] [b [bc cb]]. split.
  - intro x. rewrite a. apply b.
  - split; intros U G x y T h.
    + apply bc. apply ab. exact h.
    + apply ba. apply cb. exact h.
Qed.

Lemma replay_transfer E F :
  VEnvWF E -> Agree E F -> Replay F -> Replay E.
Proof.
  intros we ef [_ [P [fp pure]]]. constructor; [exact we|].
  exists P. exact (conj (agree_trans ef fp) pure).
Qed.

Lemma same_constants E F cs ds H ds' :
  Adds E F cs ds -> Adds E H cs ds' ->
  forall x, venv_constants F x = venv_constants H x.
Proof.
  intros [left _] [right _] x.
  assert (iff : forall a, venv_constants F x = Some a <-> venv_constants H x = Some a).
  { intro a. exact (iff_trans (left (Build_VConstVal a x))
      (iff_sym (right (Build_VConstVal a x)))). }
  destruct (venv_constants F x) as [a|], (venv_constants H x) as [b|]; try reflexivity.
  - exact (proj2 (iff b) eq_refl).
  - symmetry. exact (proj1 (iff a) eq_refl).
  - exact (proj2 (iff b) eq_refl).
Qed.

Lemma replay_schedule_step E P F H cs ds :
  Agree E P -> VEnvWF E -> VEnvWF F -> VEnvWF H ->
  Adds E F cs ds -> Adds P H cs ds -> IncludedTheory F H.
Proof.
  intros [same [forward _]] we wf wh a b. apply theory_inclusion; [exact wh| |].
  - intros c ci h.
    apply (proj2 (added_constants b (Build_VConstVal ci c))).
    destruct (proj1 (added_constants a (Build_VConstVal ci c)) h) as [new|old].
    + now left.
    + right. rewrite <- same. exact old.
  - intros d h. destruct (proj1 (added_rules a d) h) as [new|old].
    + exact (VIsDefEq_extra0 wh (proj2 (added_rules b d) (or_introl new))).
    + pose proof (forward _ _ _ _ _ (VIsDefEq_extra0 we old)) as known.
      assert (ord : venv_ordered P H).
      { constructor.
        - intros n ci f. exact (proj2 (added_constants b (Build_VConstVal ci n))
            (or_intror f)).
        - intros j m. exact (proj2 (added_rules b j) (or_intror m)). }
      exact (VEnvOrdered_preserve_VIsDefEq ord known).
Qed.

Lemma replay_fresh E P F c :
  Agree E P ->
  venv_add_const E (vcv_name c) (vcv_const c) = Some F ->
  exists H, venv_add_const P (vcv_name c) (vcv_const c) = Some H /\
    forall x, venv_constants F x = venv_constants H x.
Proof.
  intros [same _] add.
  assert (fresh : venv_constants P (vcv_name c) = None).
  { rewrite <- same. unfold venv_add_const in add.
    destruct (venv_constants E (vcv_name c)); [discriminate|reflexivity]. }
  destruct (venv_add_const_eq_none (vcv_const c) fresh) as [H a].
  exists H. split; [exact a|]. intro x.
  rewrite (venv_add_const_constants_eq _ add), (venv_add_const_constants_eq _ a), same.
  reflexivity.
Qed.

Lemma replay_added E P F H cs ds :
  Agree E P -> VEnvWF E -> VEnvWF F -> VEnvPureWF P -> VEnvPureWF H ->
  Adds E F cs ds -> Adds P H cs ds ->
  (forall x, venv_constants F x = venv_constants H x) ->
  Replay F.
Proof.
  intros ep we wf pp ph a b same. constructor; [exact wf|].
  exists H. split; [|exact ph]. split; [exact same|]. split.
  - exact (replay_schedule_step ep we wf (VEnvPureWF_wf ph) a b).
  - destruct ep as [eq [fw bw]].
    exact (replay_schedule_step (conj (fun x => eq_sym (eq x)) (conj bw fw))
      (VEnvPureWF_wf pp) (VEnvPureWF_wf ph) wf b a).
Qed.

Lemma replay_const E F c :
  Replay E -> VConstantWF E (vcv_const c) ->
  venv_add_const E (vcv_name c) (vcv_const c) = Some F -> Replay F.
Proof.
  intros [we [P [ep p]]] [ty closed] add.
  destruct (replay_fresh ep add) as (H & a & same).
  assert (tp : VConstantWF P (vcv_const c)).
  { split; [|exact closed]. destruct ty as [u t].
    exists u. exact (proj1 (proj2 ep) _ _ _ _ _ t). }
  exact (replay_added ep we (@VEnvWF_add_const _ _ _ _ we (conj ty closed) add)
    p (@VEP_add_const P _ _ H p tp a) (adds_const add) (adds_const a) same).
Qed.

Lemma replay_def E M dv :
  Replay E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some M ->
  Replay (venv_add_defeq M (vdef_to_defeq dv)).
Proof.
  intros [we [P [ep p]]] val add.
  destruct (@replay_fresh E P M (vdv_const dv) ep add) as (H & a & same).
  pose proof (proj1 (proj2 ep) _ _ _ _ _ val) as v.
  pose proof (proj1 (VDeclWF_wf we (@VDeclWF_def E M dv val add))) as wf.
  exact (replay_added ep we wf p (@VEP_add_def P dv H p v a)
    (adds_trans (@adds_const E M (vdv_const dv) add)
      (adds_rules M [vdef_to_defeq dv]))
    (adds_trans (adds_const a) (adds_rules H [vdef_to_defeq dv])) same).
Qed.

Lemma replay_proved E d :
  Replay E -> Derivable E d -> Replay (venv_add_defeq E d).
Proof.
  intros prev known. pose proof (replay_wf prev) as we.
  refine (replay_transfer (VEnvWF_add_defeq we (derivable_wf we known)) _ prev).
  split; [intro; reflexivity|]. split; intros U G x y T h.
  - exact (erase_derivable we known h).
  - exact (VEnvOrdered_preserve_VIsDefEq (venv_add_defeq_ordered _ _) h).
Qed.

Lemma replay_build E cs ds :
  Schedule E cs ds -> Replay E -> exists F, Adds E F cs ds /\ Replay F.
Proof.
  induction 1 as [E|E M c cs ds ty add rest ih
    |E M dv cs ds val add rest ih|E d cs ds known rest ih
    |E cs ds cs' ds' sameC sameD old ih]; intro prev.
  - exists E. split; [apply adds_nil|assumption].
  - destruct (ih (replay_const prev ty add)) as (F & after & r).
    exists F. exact (conj (adds_trans (adds_const add) after) r).
  - destruct (ih (replay_def prev val add)) as (F & after & r).
    exists F. exact (conj (adds_trans (@adds_const E M (vdv_const dv) add)
      (adds_trans (adds_rules M [vdef_to_defeq dv]) after)) r).
  - destruct (ih (replay_proved prev known)) as (F & after & r).
    exists F. exact (conj (adds_trans (adds_rules E [d]) after) r).
  - destruct (ih prev) as (F & [c d] & r). exists F. split; [|exact r].
    constructor; intro x.
    + rewrite <- sameC. apply c.
    + rewrite <- sameD. apply d.
Qed.

Lemma replay_target E F cs ds :
  Replay E -> VEnvWF F -> Adds E F cs ds -> Schedule E cs ds -> Replay F.
Proof.
  intros prev wf t plan. destruct (replay_build plan prev) as (H & build & rh).
  exact (replay_transfer wf (conj (same_constants t build) (adds_theory t build)) rh).
Qed.

Theorem replay_decl E d F :
  Replay E -> VDeclWF E d F -> Scheduled E d -> Replay F.
Proof.
  intros prev step plan. pose proof (replay_wf prev) as we.
  pose proof (proj1 (VDeclWF_wf we step)) as wf. destruct step.
  - exact (replay_const prev H H0).
  - exact (replay_def prev H H0).
  - exact (replay_target prev wf (adds_mutual H0) plan).
  - exact (@replay_const _ _ (vdv_const ci) prev (VDefValWF_to_VConstantWF we H) H0).
  - exact prev.
  - exact (replay_target prev wf (adds_quot H0) plan).
  - exact (replay_target prev wf (adds_induct H0) plan).
Qed.

Theorem replay_graph E F ci ns es :
  Replay E -> VConstantWF E ci -> NoDup ns ->
  (forall x, In x ns -> venv_constants E x = None) ->
  Endpoints ns es -> VEnvWF F ->
  Adds E F (map (alias_name ci) ns) (map (alias_rule ci) es) -> Replay F.
Proof.
  intros prev ty unique fresh valid wf graph.
  destruct (replay_build (star_schedule (replay_wf prev) ty unique fresh valid) prev)
    as (H & star & rh).
  exact (replay_transfer wf
    (conj (same_constants graph star)
      (graph_same_theory wf (replay_wf rh) valid graph star)) rh).
Qed.

Theorem replay_trace ds E : ScheduledTrace ds E -> Replay E.
Proof.
  induction 1 as [|E d F ds prev ih step plan].
  - constructor; [constructor|]. exists venv_empty. split; [|constructor].
    split; [intro; reflexivity|]. split; intros U G x y T h; exact h.
  - exact (replay_decl ih step plan).
Qed.

Theorem replay_history E :
  Replay E -> exists P ds, PureHistory P ds /\ Agree E P.
Proof.
  intros [_ [P [eq p]]]. destruct (pure_history p) as [ds hist].
  exists P, ds. exact (conj hist eq).
Qed.

Print Assumptions replay_const.
Print Assumptions replay_def.
Print Assumptions replay_proved.
Print Assumptions replay_build.
Print Assumptions replay_decl.
Print Assumptions replay_graph.
Print Assumptions replay_trace.
Print Assumptions replay_history.
