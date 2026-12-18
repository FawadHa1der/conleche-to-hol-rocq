(** Total type synthesis on raw terms. In addition to typing the
    returned expression, we identify its precise syntax by LeanPort's
    original deterministic inference relation. *)
From Joint Require Import EquationsDecision EquationsProof EquationsInfer
  NestRun NestAsSort Injectivity StrengthDecSearch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.
Local Abbreviation ppE := (PatternParamsFor_empty empty_injectivity).

(** Dropping validation preserves successful output literally, without
    increasing fuel. No correctness hypothesis on comparison is used. *)
Theorem checkedInfer_erases {c n U G x T} :
  checkedInfer c n U G x = respond T -> inferTypeRun n G x = Some T.
Proof.
  revert G T. induction x as [i|u|z ls|f ih a ia|A ih b ib|A ih B ib];
    intros G T h; cbn [checkedInfer inferTypeRun] in *.
  - injection h as H; congruence.
  - destruct (levelScoped U u); [injection h as H; congruence|discriminate].
  - discriminate.
  - destruct (checkedInfer c n U G f) as [[F|]|] eqn:ef; try discriminate.
    destruct (checkedInfer c n U G a) as [[Y|]|] eqn:ey; try discriminate.
    cbn [continueWith] in h. unfold checkApplication in h. rewrite (ih _ _ ef).
    destruct (headRun n F) as [[| | | | |X B]|]; try discriminate.
    destruct (c n G Y X) as [[|]|]; [injection h as H; congruence|discriminate|discriminate].
  - destruct (checkedInfer c n U G A) as [[X|]|] eqn:ex; try discriminate.
    cbn [continueWith] in h. destruct (checkSortHead n X) as [[u|]|] eqn:eu; try discriminate.
    destruct (checkedInfer c n U (A :: G) b) as [[Y|]|] eqn:ey; try discriminate.
    rewrite (ib _ _ ey). cbn [continueWith] in h. injection h as H; congruence.
  - destruct (checkedInfer c n U G A) as [[X|]|] eqn:ex; try discriminate.
    destruct (checkedInfer c n U (A :: G) B) as [[Y|]|] eqn:ey;
      cbn [continueWith] in h; unfold checkSortHead in h;
      destruct (headRun n X) as [[|u| | | |]|] eqn:eu; try discriminate.
    cbn [continueWith] in h. destruct (headRun n Y) as [[|v| | | |]|] eqn:ev; try discriminate.
    rewrite (ih _ _ ex), (ib _ _ ey). cbn [continueWith] in h. rewrite eu, ev. now injection h as ->.
Qed.

Definition rawInfer n U G x : Answer VExpr :=
  match contextRun runGeneral n U G with
  | Some true => checkedInfer runGeneral n U G x
  | Some false => reject
  | None => None
  end.

Lemma rawInfer_stable {n m U G x} :
  n <= m -> Above (rawInfer n U G x) (rawInfer m U G x).
Proof.
  intro le. unfold rawInfer.
  destruct (contextRun runGeneral n U G) as [[|]|] eqn:h.
  - rewrite (@contextRun_mono U G n m _ h le). exact (checkedInfer_stable general_stable le).
  - rewrite (@contextRun_mono U G n m _ h le). apply above_same.
  - intros p hp. discriminate.
Qed.

Definition infers U G x T := VCtxWF E U G /\ VInferType E U vpat_empty G x T.
Definition invalid U G x := ~ (VCtxWF E U G /\ VExprWF E U G x).

Theorem rawInfer_complete {U G x} :
  Decides (fun n => rawInfer n U G x) (infers U G x) (invalid U G x).
Proof.
  destruct (@contextRun_complete _ U G general_correct) as [[|] [i [test wf]]].
  - pose proof (proj1 wf eq_refl) as wg.
    destruct (@checkedInfer_complete _ general_correct U G x wg) as [[T|] [j [ht run]]].
    + exists (Some T), (i+j). split.
      * split; [exact wg|]. exact (inferTypeRun_sound empty_injectivity wg ht
          (checkedInfer_erases (run j (Nat.le_refl j)))).
      * intros n le. unfold rawInfer. rewrite (test n ltac:(lia)). now apply run; lia.
    + exists None, (i+j). split.
      * intros [_ h]. exact (ht h).
      * intros n le. unfold rawInfer. rewrite (test n ltac:(lia)). now apply run; lia.
  - exists None, i. split.
    + intros [wg _]. discriminate (proj2 wf wg).
    + intros n le. unfold rawInfer. now rewrite (test n le).
Qed.

Theorem rawInfer_result {n U G x o} :
  rawInfer n U G x = Some o ->
  match o with Some T => infers U G x T | None => invalid U G x end.
Proof.
  intro run. destruct (@rawInfer_complete U G x) as [a [k [ok stable]]].
  pose proof (@rawInfer_stable n (n+k) U G x ltac:(lia) o run) as e.
  rewrite (stable (n+k) ltac:(lia)) in e. now injection e as <-.
Qed.

Theorem rawInfer_exact {n U G x o} :
  rawInfer n U G x = Some o ->
  forall T, o = Some T <-> VCtxWF E U G /\ VInferType E U vpat_empty G x T.
Proof.
  intro run. pose proof (rawInfer_result run) as ok. intro T.
  split; [intros ->; exact ok|]. intros [wg inf].
  destruct o as [A|].
  - f_equal. exact (VInferType_determ ppE (proj2 ok) inf).
  - exfalso. apply ok. split; [exact wg|]. exists T. exact (VInferType_hasType ppE wg inf).
Qed.

Lemma rawInfer_terminates U G x : exists n, has_answer (fun m => rawInfer m U G x) n.
Proof.
  destruct (@rawInfer_complete U G x) as [o [k [_ run]]].
  exists k. unfold has_answer. rewrite (run k (Nat.le_refl _)). exact I.
Qed.

Definition synthesize U G x : option VExpr :=
  proj1_sig (search_answer (r:=fun m => rawInfer m U G x) (rawInfer_terminates U G x)).

Lemma synthesize_witness U G x : exists n, rawInfer n U G x = Some (synthesize U G x).
Proof.
  exact (proj2_sig (search_answer (r:=fun m => rawInfer m U G x) (rawInfer_terminates U G x))).
Qed.

Theorem synthesize_exact U G x T :
  synthesize U G x = Some T <-> VCtxWF E U G /\ VInferType E U vpat_empty G x T.
Proof.
  destruct (synthesize_witness U G x) as [n h]. exact (rawInfer_exact h T).
Qed.

Theorem synthesize_reject U G x :
  synthesize U G x = None <-> ~ (VCtxWF E U G /\ VExprWF E U G x).
Proof.
  destruct (synthesize_witness U G x) as [n h]. split.
  - intro err. rewrite err in h. exact (rawInfer_result h).
  - intro bad. destruct (synthesize U G x) as [T|]; [|reflexivity].
    destruct (rawInfer_result h) as [wg inf]. exfalso. apply bad.
    split; [exact wg|]. exists T. exact (VInferType_hasType ppE wg inf).
Qed.

Definition certified_synthesis U G x :
  { T : VExpr | VCtxWF E U G /\ VHasType E U G x T /\ VInferType E U vpat_empty G x T }
    + {~ (VCtxWF E U G /\ VExprWF E U G x)}.
Proof.
  destruct (synthesize U G x) as [T|] eqn:run.
  - left. exists T. destruct (proj1 (synthesize_exact U G x T) run) as [wg inf].
    exact (conj wg (conj (VInferType_hasType ppE wg inf) inf)).
  - right. exact (proj1 (synthesize_reject U G x) run).
Defined.

Print Assumptions checkedInfer_erases.
Print Assumptions rawInfer_complete.
Print Assumptions rawInfer_exact.
Print Assumptions synthesize_exact.
Print Assumptions synthesize_reject.
Print Assumptions certified_synthesis.
