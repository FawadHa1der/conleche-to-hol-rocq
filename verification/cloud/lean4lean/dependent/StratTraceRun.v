(** Raw decidable conversion along pure declaration histories.
    The inputs are checked together, including the open context. A
    history is required for execution, while propositional decidability
    also follows from the original Prop-valued purity witness. *)
From Joint Require Export StratTraceLower EquationsDecision.
From Joint Require Import StrengthValidate StrengthDecSearch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition pureRun (ds : list VDecl) n U G x y :=
  match lowerHistory ds U G x y with
  | None => Some false
  | Some (query D p q) => optAnd (contextRun runGeneral n U D) (defEqURun n U D p q)
  end.

Theorem pureRun_mono {ds n m U G x y b} :
  pureRun ds n U G x y = Some b -> n <= m -> pureRun ds m U G x y = Some b.
Proof.
  unfold pureRun. intros run le.
  destruct (lowerHistory ds U G x y) as [[D p q]|]; [|exact run].
  eapply above_optAnd; [| |exact run].
  - exact (@contextRun_stable _ n m U D general_stable le).
  - intros v h. exact (runDefEqU_stable general_stable h le).
Qed.

Theorem pureRun_complete {E ds U G x y} :
  PureHistory E ds ->
  Settles (fun n => pureRun ds n U G x y) (VCtxWF E U G /\ VIsDefEqU E U G x y).
Proof.
  intro history.
  apply (settles_iff (P:=validQuery venv_empty U (lowerHistory ds U G x y)));
    [|exact (lowerHistory_correct history)].
  unfold pureRun. destruct (lowerHistory ds U G x y) as [[D p q]|].
  - apply settles_and; [exact (contextRun_complete general_correct)|].
    intro wd. exact (@runDefEqU_complete _ general_correct U D p q wd).
  - apply settles_false. tauto.
Qed.

Theorem pureRun_exact {E ds n U G x y b} :
  PureHistory E ds -> pureRun ds n U G x y = Some b ->
  (b = true <-> VCtxWF E U G /\ VIsDefEqU E U G x y).
Proof.
  intros history run. exact (settles_sound (@pureRun_complete E ds U G x y history)
    (fun _ _ _ => pureRun_mono) run).
Qed.

Definition pure_decide_conversionU {E ds} (history : PureHistory E ds) U G x y :
  {VCtxWF E U G /\ VIsDefEqU E U G x y} + {~ (VCtxWF E U G /\ VIsDefEqU E U G x y)} :=
  settles_dec (@pureRun_complete E ds U G x y history) (fun _ _ _ => pureRun_mono).

Theorem pure_conversion_decidable {E U G x y} :
  VEnvPureWF E -> VCtxWF E U G -> VIsDefEqU E U G x y \/ ~ VIsDefEqU E U G x y.
Proof.
  intros pure wg. destruct (pure_history pure) as [ds history].
  destruct (pure_decide_conversionU history U G x y); tauto.
Qed.

Print Assumptions pureRun_mono.
Print Assumptions pureRun_complete.
Print Assumptions pureRun_exact.
Print Assumptions pure_decide_conversionU.
Print Assumptions pure_conversion_decidable.
