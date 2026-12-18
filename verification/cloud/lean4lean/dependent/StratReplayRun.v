(** Check a raw list of pure declarations without a history premise.
    The older declarations are validated before checking a new type
    or value. A timeout is distinct from a definite rejection. *)
From Joint Require Export StratReplay StrengthPure.
From Joint Require Import StrengthDecSearch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition declarationRun ds d n :=
  match d with
  | VDAxiom cv => pureTypeRun ds n (vcv_uvars cv) [] (vcv_type cv)
  | VDDef dv | VDOpaque dv | VDExample dv =>
      pureCheckRun ds n (vdv_uvars dv) [] (vdv_value dv) (vdv_type dv)
  | _ => Some false
  end.

Definition extendRun E ds d n : Answer VEnv :=
  match declarationRun ds d n with
  | Some true => Some (extendDecl E d)
  | Some false => reject
  | None => None
  end.

Fixpoint historyRun (ds : list VDecl) (n : nat) : Answer VEnv :=
  match ds with
  | [] => respond venv_empty
  | d :: rest => continueWith (historyRun rest n) (fun E => extendRun E rest d n)
  end.

Lemma declarationRun_complete {E ds d} :
  PureHistory E ds -> Settles (declarationRun ds d) (preDecl E d).
Proof.
  intro tr. destruct d as [cv|dv|dv|dv| | |]; cbn [preDecl declarationRun];
    try (apply settles_false; tauto).
  - apply (settles_iff (@pureTypeRun_complete E ds (vcv_uvars cv) [] (vcv_type cv) tr)).
    split.
    + intros [_ [u h]]. split; [now exists u|].
      exact (proj1 (VIsDefEq_closedN (VEnvWF_closed (VEnvPureWF_wf (history_pure tr)))
        h (I : VCtxClosed []))).
    + intros [ok _]. exact (conj I ok).
  - apply (settles_iff (@pureCheckRun_complete E ds (vdv_uvars dv) []
      (vdv_value dv) (vdv_type dv) tr)). cbn [VCtxWF]. unfold VDefValWF. tauto.
  - apply (settles_iff (@pureCheckRun_complete E ds (vdv_uvars dv) []
      (vdv_value dv) (vdv_type dv) tr)). cbn [VCtxWF]. unfold VDefValWF. tauto.
  - apply (settles_iff (@pureCheckRun_complete E ds (vdv_uvars dv) []
      (vdv_value dv) (vdv_type dv) tr)). cbn [VCtxWF]. unfold VDefValWF. tauto.
Qed.

Lemma declarationRun_stable {ds d n m} :
  n <= m -> Above (declarationRun ds d n) (declarationRun ds d m).
Proof.
  intros le b run. destruct d; cbn [declarationRun] in *; try exact run;
    [exact (pureTypeRun_mono run le)| | |]; exact (pureCheckRun_mono run le).
Qed.

Lemma extendRun_stable {E ds d n m} :
  n <= m -> Above (extendRun E ds d n) (extendRun E ds d m).
Proof.
  intro le. unfold extendRun. destruct (declarationRun ds d n) as [b|] eqn:test.
  - rewrite (declarationRun_stable le test). exact above_same.
  - intros o bad. discriminate.
Qed.

Theorem historyRun_stable {ds n m} :
  n <= m -> Above (historyRun ds n) (historyRun ds m).
Proof.
  intro le. induction ds as [|d ds ih]; [exact above_same|].
  cbn [historyRun]. apply above_continue; [exact ih|].
  intros. exact (extendRun_stable le).
Qed.

Lemma extendRun_complete {E ds d} :
  PureHistory E ds ->
  Decides (extendRun E ds d) (fun F => PureHistory F (d :: ds))
    (~ exists F, PureHistory F (d :: ds)).
Proof.
  intro tr. destruct (@declarationRun_complete E ds d tr) as [[|] [k [run ok]]].
  - exists (extendDecl E d), k. split.
    + destruct (extendDecl E d) as [F|] eqn:ext.
      * exact (proj1 (history_extension tr) (conj (proj1 ok eq_refl) ext)).
      * intros [F hf]. destruct (proj2 (history_extension tr) hf) as [_ bad]. congruence.
    + intros n le. unfold extendRun. now rewrite (run n le).
  - exists None, k. split.
    + intros [F hf]. destruct (proj2 (history_extension tr) hf) as [bad _].
      discriminate (proj2 ok bad).
    + intros n le. unfold extendRun. now rewrite (run n le).
Qed.

Theorem historyRun_complete ds :
  Decides (historyRun ds) (fun E => PureHistory E ds) (~ exists E, PureHistory E ds).
Proof.
  induction ds as [|d ds ih].
  - exists (Some venv_empty), 0. split; [exact ph_empty|reflexivity].
  - cbn [historyRun]. eapply decides_continue; [exact ih| |].
    + intros bad [F tr]. destruct (history_step tr) as [E [h _]]. apply bad. now exists E.
    + intros E h. exact (extendRun_complete h).
Qed.

Theorem historyRun_exact {ds n o} :
  historyRun ds n = Some o -> forall E, o = Some E <-> PureHistory E ds.
Proof.
  intro run. destruct (historyRun_complete ds) as [p [k [ok stable]]].
  pose proof (@historyRun_stable ds n (n+k) ltac:(lia) o run) as h.
  rewrite (stable (n+k) ltac:(lia)) in h. injection h as ->.
  intro E. split; [intros ->; exact ok|].
  intro he. destruct o as [F|].
  - f_equal. exact (history_unique ok he).
  - exfalso. apply ok. now exists E.
Qed.

Corollary historyRun_port {ds n o} :
  historyRun ds n = Some o ->
  forall E, o = Some E <-> Forall supportedDecl ds /\ VEnvDeclsWF ds E.
Proof. intros run E. rewrite <- history_characterization. exact (historyRun_exact run E). Qed.

Definition history_valid_dec ds :
  {exists E, PureHistory E ds} + {~ exists E, PureHistory E ds} :=
  settles_dec (decides_accept (historyRun_complete ds))
    (fun _ _ _ h le => above_accepted (historyRun_stable le) h).

Print Assumptions declarationRun_complete.
Print Assumptions historyRun_stable.
Print Assumptions historyRun_complete.
Print Assumptions historyRun_exact.
Print Assumptions historyRun_port.
Print Assumptions history_valid_dec.
