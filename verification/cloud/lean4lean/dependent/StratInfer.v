(** Inference for arbitrary raw declarations, context and term.
    A returned type is valid and represents the entire conversion
    class of valid types. Definite rejection has an exact negative
    specification. No history or typing derivation is supplied. *)
From Joint Require Export StratSynthesis StrengthQuery.
From Joint Require Import Injectivity StrengthDecSearch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition inferRun ds n U G x : Answer VExpr :=
  continueWith (historyRun ds n) (fun _ => pureInfer ds n U G x).

Theorem inferRun_stable {ds n m U G x} :
  n <= m -> Above (inferRun ds n U G x) (inferRun ds m U G x).
Proof.
  intro le. unfold inferRun. apply above_continue.
  - exact (historyRun_stable le).
  - intros. exact (pureInfer_stable le).
Qed.

Lemma valid_in_history {E ds U G q} :
  PureHistory E ds ->
  (ValidRequest ds U G q <-> VCtxWF E U G /\ requested E U G q).
Proof.
  intro hist. split.
  - intros [ok [F [hf good]]].
    assert (E = F) by exact (history_unique hist
      (proj2 (history_characterization F ds) (conj ok hf))).
    now subst F.
  - intro good. destruct (pure_accepted hist) as [ok port].
    split; [exact ok|]. exists E. now split.
Qed.

Theorem inferRun_complete ds U G x :
  Decides (fun n => inferRun ds n U G x)
    (fun A => ValidRequest ds U G (CheckAt x A)) (~ ValidRequest ds U G (CheckTerm x)).
Proof.
  unfold inferRun. eapply decides_continue; [exact (historyRun_complete ds)| |].
  - intros no [ok [E [port _]]]. apply no. exists E.
    exact (proj2 (history_characterization E ds) (conj ok port)).
  - intros E h. destruct (@pureInfer_complete E ds U G x h)
      as [[A|] [k [ok run]]].
    + exists (Some A), k. split; [|exact run].
      exact (proj2 (valid_in_history (q:=CheckAt x A) h) ok).
    + exists None, k. split; [|exact run].
      intro good. exact (ok (proj1 (valid_in_history h) good)).
Qed.

Theorem inferRun_result {ds n U G x o} :
  inferRun ds n U G x = Some o ->
  match o with
  | Some T => ValidRequest ds U G (CheckAt x T)
  | None => ~ ValidRequest ds U G (CheckTerm x)
  end.
Proof.
  intro run.
  destruct (inferRun_complete ds U G x) as [p [k [ok stable]]].
  pose proof (@inferRun_stable ds n (n+k) U G x ltac:(lia) o run) as eq.
  rewrite (stable (n+k) ltac:(lia)) in eq. now injection eq as <-.
Qed.

Theorem inferRun_exact {ds n U G x o} :
  inferRun ds n U G x = Some o ->
  forall T, (exists A, o = Some A /\ ValidRequest ds U G (Convert A T)) <->
    ValidRequest ds U G (CheckAt x T).
Proof.
  intros run T. pose proof (inferRun_result run) as ok.
  destruct o as [A|].
  - destruct ok as [supported [E [trace [wg tx]]]].
    pose proof (proj2 (history_characterization E ds) (conj supported trace)) as hist.
    pose proof (VEnvPureWF_wf (history_pure hist)) as wf.
    pose proof (pure_injectivity (history_pure hist)) as inj.
    split.
    + intros [B [eq good]]. injection eq as <-.
      destruct (proj1 (valid_in_history hist) good) as [_ ab].
      exact (proj2 (valid_in_history (q:=CheckAt x T) hist)
        (conj wg (VHasType_defeqU_r wf inj wg ab tx))).
    + intro good. exists A. split; [reflexivity|].
      destruct (proj1 (valid_in_history hist) good) as [_ tt].
      exact (proj2 (valid_in_history (q:=Convert A T) hist)
        (conj wg (VIsDefEq_uniqU wf inj wg tx tt))).
  - split; [intros [? [bad _]]; discriminate|].
    intros [supported [E [trace [wg tx]]]]. exfalso. apply ok.
    split; [exact supported|]. exists E. split; [exact trace|].
    split; [exact wg|]. now exists T.
Qed.

Theorem inferRun_reject {ds n U G x o} :
  inferRun ds n U G x = Some o ->
  (o = None <-> ~ ValidRequest ds U G (CheckTerm x)).
Proof.
  intro run. pose proof (inferRun_result run) as ok.
  split; [intros ->;exact ok|]. intro bad. destruct o as [A|]; [|reflexivity].
  destruct ok as [supported [E [trace [wg tx]]]]. exfalso. apply bad.
  split; [exact supported|]. exists E. split; [exact trace|].
  split; [exact wg|]. now exists A.
Qed.

Print Assumptions inferRun_stable.
Print Assumptions inferRun_complete.
Print Assumptions inferRun_result.
Print Assumptions inferRun_exact.
Print Assumptions inferRun_reject.
