(** Exact checking from pure histories. No preliminary well-formedness
    premises are needed for the terms, requested type, or local context.
    The supplied history certifies the global declarations. *)
From Joint Require Export StratTraceRun StrengthCast.
From Joint Require Import Injectivity StrengthDecSearch.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma pureRun_complete_iff {E ds U G x y P} :
  PureHistory E ds -> (VCtxWF E U G -> (VIsDefEqU E U G x y <-> P)) ->
  Settles (fun n => pureRun ds n U G x y) (VCtxWF E U G /\ P).
Proof.
  intros hist h. apply (settles_iff (@pureRun_complete E ds U G x y hist)).
  split; intros [wg eq]; split; try exact wg; now apply (h wg).
Qed.

Definition pureTypeRun ds n U G T := pureRun ds n U G (test_type T) (test_type T).

Theorem pureTypeRun_mono {ds n m U G T b} :
  pureTypeRun ds n U G T = Some b -> n <= m -> pureTypeRun ds m U G T = Some b.
Proof. exact pureRun_mono. Qed.

Theorem pureTypeRun_complete {E ds U G T} :
  PureHistory E ds ->
  Settles (fun n => pureTypeRun ds n U G T) (VCtxWF E U G /\ VIsType E U G T).
Proof.
  intro hist. apply (pureRun_complete_iff hist). intro wg.
  exact (annotation_type (VEnvPureWF_wf (history_pure hist)) wg).
Qed.

Theorem pureTypeRun_exact {E ds n U G T b} :
  PureHistory E ds -> pureTypeRun ds n U G T = Some b ->
  (b = true <-> VCtxWF E U G /\ VIsType E U G T).
Proof.
  intros hist run. exact (settles_sound (@pureTypeRun_complete E ds U G T hist)
    (fun _ _ _ => pureTypeRun_mono) run).
Qed.

Definition pure_decide_type {E ds} (hist : PureHistory E ds) U G T :
  {VCtxWF E U G /\ VIsType E U G T} + {~ (VCtxWF E U G /\ VIsType E U G T)} :=
  settles_dec (@pureTypeRun_complete E ds U G T hist)
    (fun _ _ _ => pureTypeRun_mono).

Definition pureCheckRun ds n U G x T := pureRun ds n U G (annotate_term T x) x.

Theorem pureCheckRun_mono {ds n m U G x T b} :
  pureCheckRun ds n U G x T = Some b -> n <= m -> pureCheckRun ds m U G x T = Some b.
Proof. exact pureRun_mono. Qed.

Theorem pureCheckRun_complete {E ds U G x T} :
  PureHistory E ds ->
  Settles (fun n => pureCheckRun ds n U G x T) (VCtxWF E U G /\ VHasType E U G x T).
Proof.
  intro hist. apply (pureRun_complete_iff hist). intro wg.
  exact (annotation_check (VEnvPureWF_wf (history_pure hist))
    (pure_injectivity (history_pure hist)) wg).
Qed.

Theorem pureCheckRun_exact {E ds n U G x T b} :
  PureHistory E ds -> pureCheckRun ds n U G x T = Some b ->
  (b = true <-> VCtxWF E U G /\ VHasType E U G x T).
Proof.
  intros hist run. exact (settles_sound (@pureCheckRun_complete E ds U G x T hist)
    (fun _ _ _ => pureCheckRun_mono) run).
Qed.

Definition pure_decide_has_type {E ds} (hist : PureHistory E ds) U G x T :
  {VCtxWF E U G /\ VHasType E U G x T} + {~ (VCtxWF E U G /\ VHasType E U G x T)} :=
  settles_dec (@pureCheckRun_complete E ds U G x T hist)
    (fun _ _ _ => pureCheckRun_mono).

Definition pureDefEqRun ds n U G x y T := pureRun ds n U G (annotate_term T x) y.

Theorem pureDefEqRun_mono {ds n m U G x y T b} :
  pureDefEqRun ds n U G x y T = Some b -> n <= m -> pureDefEqRun ds m U G x y T = Some b.
Proof. exact pureRun_mono. Qed.

Theorem pureDefEqRun_complete {E ds U G x y T} :
  PureHistory E ds ->
  Settles (fun n => pureDefEqRun ds n U G x y T) (VCtxWF E U G /\ VIsDefEq E U G x y T).
Proof.
  intro hist. apply (pureRun_complete_iff hist). intro wg.
  exact (annotation_eq (VEnvPureWF_wf (history_pure hist))
    (pure_injectivity (history_pure hist)) wg).
Qed.

Theorem pureDefEqRun_exact {E ds n U G x y T b} :
  PureHistory E ds -> pureDefEqRun ds n U G x y T = Some b ->
  (b = true <-> VCtxWF E U G /\ VIsDefEq E U G x y T).
Proof.
  intros hist run. exact (settles_sound (@pureDefEqRun_complete E ds U G x y T hist)
    (fun _ _ _ => pureDefEqRun_mono) run).
Qed.

Definition pure_decide_conversion {E ds} (hist : PureHistory E ds) U G x y T :
  {VCtxWF E U G /\ VIsDefEq E U G x y T} + {~ (VCtxWF E U G /\ VIsDefEq E U G x y T)} :=
  settles_dec (@pureDefEqRun_complete E ds U G x y T hist)
    (fun _ _ _ => pureDefEqRun_mono).

Definition pureTermRun ds n U G x := pureRun ds n U G x x.

Theorem pureTermRun_mono {ds n m U G x b} :
  pureTermRun ds n U G x = Some b -> n <= m -> pureTermRun ds m U G x = Some b.
Proof. exact pureRun_mono. Qed.

Theorem pureTermRun_complete {E ds U G x} :
  PureHistory E ds ->
  Settles (fun n => pureTermRun ds n U G x) (VCtxWF E U G /\ VExprWF E U G x).
Proof.
  exact (@pureRun_complete E ds U G x x).
Qed.

Theorem pureTermRun_exact {E ds n U G x b} :
  PureHistory E ds -> pureTermRun ds n U G x = Some b ->
  (b = true <-> VCtxWF E U G /\ VExprWF E U G x).
Proof.
  intros hist run. exact (settles_sound (@pureTermRun_complete E ds U G x hist)
    (fun _ _ _ => pureTermRun_mono) run).
Qed.

Definition pure_decide_term {E ds} (hist : PureHistory E ds) U G x :
  {VCtxWF E U G /\ VExprWF E U G x} + {~ (VCtxWF E U G /\ VExprWF E U G x)} :=
  settles_dec (@pureTermRun_complete E ds U G x hist)
    (fun _ _ _ => pureTermRun_mono).

Definition pureCtxRun ds n U G := pureRun ds n U G (VSort VLZero) (VSort VLZero).

Theorem pureCtxRun_mono {ds n m U G b} :
  pureCtxRun ds n U G = Some b -> n <= m -> pureCtxRun ds m U G = Some b.
Proof. exact pureRun_mono. Qed.

Theorem pureCtxRun_complete {E ds U G} :
  PureHistory E ds ->
  Settles (fun n => pureCtxRun ds n U G) (VCtxWF E U G).
Proof.
  intro hist. apply (settles_iff (@pureRun_complete E ds U G (VSort VLZero) (VSort VLZero) hist)).
  split; [apply proj1|]. intro wg. split; [exact wg|].
  exists (VSort (VLSucc VLZero)). exact (VHasType_sort E U G VLZero I).
Qed.

Theorem pureCtxRun_exact {E ds n U G b} :
  PureHistory E ds -> pureCtxRun ds n U G = Some b ->
  (b = true <-> VCtxWF E U G).
Proof.
  intros hist run. exact (settles_sound (@pureCtxRun_complete E ds U G hist)
    (fun _ _ _ => pureCtxRun_mono) run).
Qed.

Definition pure_decide_context {E ds} (hist : PureHistory E ds) U G :
  {VCtxWF E U G} + {~ (VCtxWF E U G)} :=
  settles_dec (@pureCtxRun_complete E ds U G hist)
    (fun _ _ _ => pureCtxRun_mono).

Print Assumptions pureTypeRun_exact.
Print Assumptions pure_decide_type.
Print Assumptions pureCheckRun_exact.
Print Assumptions pure_decide_has_type.
Print Assumptions pureDefEqRun_exact.
Print Assumptions pure_decide_conversion.
Print Assumptions pureTermRun_exact.
Print Assumptions pure_decide_term.
Print Assumptions pureCtxRun_exact.
Print Assumptions pure_decide_context.
