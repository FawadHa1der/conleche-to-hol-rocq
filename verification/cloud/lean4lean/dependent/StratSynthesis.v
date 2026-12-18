(** Type inference through a pure environment. A successful run computes
    a type in the original signature. It need not reproduce the spelling
    chosen by a different inference algorithm, so exactness is stated
    using the original LeanPort notion of definitional equality. *)
From Joint Require Export StratRestore StratReplayRun.
From Joint Require Import EquationsSynthesis Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint pureInfer ds n U G x : Answer VExpr :=
  match ds with
  | [] => rawInfer n U G x
  | d :: rest =>
    match lowerOne d U G x x with
    | None => reject
    | Some (query D p _) =>
      continueWith (pureInfer rest n U D p) (fun A => respond (restoreOne d G x A))
    end
  end.

Definition InfersType E U G x T := VCtxWF E U G /\ VHasType E U G x T.
Definition NotTypable E U G x := ~ (VCtxWF E U G /\ VExprWF E U G x).

Lemma pureInfer_stable {ds n m U G x} :
  n <= m -> Above (pureInfer ds n U G x) (pureInfer ds m U G x).
Proof.
  intros le. revert G x. induction ds as [|d ds ih]; intros G x.
  - exact (rawInfer_stable le).
  - cbn [pureInfer]. destruct (lowerOne d U G x x) as [[D p q]|]; [|exact above_same].
    apply above_continue; [apply ih|intros; exact above_same].
Qed.

Lemma lowerOne_complete {E F ds d U G x} :
  PureHistory E ds -> preDecl E d -> extendDecl E d = Some F ->
  (validQuery E U (lowerOne d U G x x) <-> VCtxWF F U G /\ VExprWF F U G x).
Proof.
  intros hist check add. pose proof (history_pure hist) as pure.
  destruct d as [cv|dv|dv|dv| | |]; cbn [preDecl extendDecl lowerOne] in *;
    try contradiction.
  - exact (lowerConstant_correct pure check add).
  - destruct (venv_add_const E (vdv_name dv) (vdv_to_constant dv)) eqn:ext; [|discriminate].
    injection add as <-. exact (lowerDefinition_correct pure check ext).
  - exact (lowerConstant_correct pure (VDefValWF_to_VConstantWF (VEnvPureWF_wf pure) check) add).
  - injection add as <-. reflexivity.
Qed.

Lemma lowerOne_restore {E F ds d U G x D p q T} :
  PureHistory E ds -> preDecl E d -> extendDecl E d = Some F ->
  lowerOne d U G x x = Some (query D p q) ->
  InfersType E U D p T -> InfersType F U G x (restoreOne d G x T).
Proof.
  intros hist check add lowered [wd tp]. pose proof (history_pure hist) as pure.
  destruct d as [cv|dv|dv|dv| | |]; cbn [preDecl extendDecl lowerOne restoreOne] in *;
    try contradiction.
  - exact (lowerConstant_restore pure check add lowered wd tp).
  - destruct (venv_add_const E (vdv_name dv) (vdv_to_constant dv)) eqn:ext; [|discriminate].
    injection add as <-. exact (lowerDefinition_restore pure check ext lowered wd tp).
  - exact (lowerConstant_restore pure (VDefValWF_to_VConstantWF (VEnvPureWF_wf pure) check)
      add lowered wd tp).
  - injection add as <-. injection lowered as <- <- <-. exact (conj wd tp).
Qed.

Theorem pureInfer_complete {E ds U G x} :
  PureHistory E ds ->
  Decides (fun n => pureInfer ds n U G x) (InfersType E U G x) (NotTypable E U G x).
Proof.
  revert E G x. induction ds as [|d ds ih]; intros F G x hist.
  - inversion hist; subst.
    destruct (@rawInfer_complete U G x) as [[T|] [k [ok run]]].
    + exists (Some T), k. split; [|exact run].
      destruct ok as [wg inf]. exact (conj wg
        (VInferType_hasType (PatternParamsFor_empty empty_injectivity) wg inf)).
    + exists None, k. exact (conj ok run).
  - destruct (history_step hist) as [E [tr _]].
    destruct (proj2 (history_extension tr) hist) as [check add].
    pose proof (@lowerOne_complete E F ds d U G x tr check add) as same.
    cbn [pureInfer]. destruct (lowerOne d U G x x) as [[D p q]|] eqn:low.
    + pose proof (lowerOne_reflexive low) as r. subst q.
      eapply decides_continue; [exact (ih E D p tr)| |].
      * intros no h. apply no. exact (proj2 same h).
      * intros T ok. apply decides_respond. exact (lowerOne_restore tr check add low ok).
    + apply decides_reject. intros h. exact (proj2 same h).
Qed.

Theorem pureInfer_result {E ds n U G x o} :
  PureHistory E ds -> pureInfer ds n U G x = Some o ->
  match o with Some T => InfersType E U G x T | None => NotTypable E U G x end.
Proof.
  intros tr run. destruct (@pureInfer_complete E ds U G x tr) as [p [k [ok stable]]].
  pose proof (@pureInfer_stable ds n (n+k) U G x ltac:(lia) o run) as h.
  rewrite (stable (n+k) ltac:(lia)) in h. now injection h as <-.
Qed.

Theorem pureInfer_exact {E ds n U G x o} :
  PureHistory E ds -> pureInfer ds n U G x = Some o ->
  forall T, (exists A, o = Some A /\ VIsDefEqU E U G A T) <->
    VCtxWF E U G /\ VHasType E U G x T.
Proof.
  intros tr run T.
  pose proof (VEnvPureWF_wf (history_pure tr)) as wf.
  pose proof (pure_injectivity (history_pure tr)) as inj.
  pose proof (pureInfer_result tr run) as ok.
  destruct o as [A|]; split.
  - intros [B [eq ab]]. injection eq as <-.
    exact (conj (proj1 ok) (VHasType_defeqU_r wf inj (proj1 ok) ab (proj2 ok))).
  - intros [wg tx]. exists A. split; [reflexivity|].
    exact (VIsDefEq_uniqU wf inj wg (proj2 ok) tx).
  - intros [A [bad _]]. discriminate.
  - intros [wg tx]. exfalso. exact (ok (conj wg (ex_intro _ T tx))).
Qed.

Print Assumptions pureInfer_stable.
Print Assumptions pureInfer_complete.
Print Assumptions pureInfer_result.
Print Assumptions pureInfer_exact.
