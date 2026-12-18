(** Endpoints across both projects. Inference is the original public
    LeanPort entry point. The experiment with a local repair lives only
    in Joint.Repair and is never substituted into an imported module. *)
From Stdlib Require Import List.
From LeanPort Require Import LevelSat.
From ConLeche Require Import Syntax LevelCompare Kernel BlockInstall.
From Joint Require Import UniverseBridge EveryName Repair KernelBinder KnotBinder
  DecodeCNF BinderProbe.
Import UniverseCompare BlockInstallation.
Unset Implicit Arguments.

(** Total reference procedure for checking the experimental comparison.
    A timeout of the experiment is kept distinct from both booleans. *)
Theorem determinate_agreement fuel u v b :
  patched_equiv fuel u v = Some b -> decide u v = LP.Accept b.
Proof.
  intro result. pose proof (patched_equiv_exact _ _ _ _ result) as h.
  destruct b.
  - apply decision_exact. now apply h.
  - destruct (decision_total u v) as [[|] d]; [|exact d].
    pose proof (proj2 h (proj1 (decision_exact u v) d)). discriminate.
Qed.

Theorem strict_repair :
  isEquiv (con left_level) (con right_level) = Some false /\
  patched_equiv defaultFuel (con left_level) (con right_level) = Some true.
Proof. split; reflexivity. Qed.

(** A total classifier. The second algorithm is invoked only when the
    first returns None. Equality never licenses a production cache write. *)
Definition combined fuel u v :=
  match patched_equiv fuel u v with
  | Some b => LP.Accept b
  | None => decide u v
  end.

Theorem combined_exact fuel u v : combined fuel u v = decide u v.
Proof.
  unfold combined. destruct (patched_equiv fuel u v) eqn:h; [|reflexivity].
  symmetry. exact (determinate_agreement _ _ _ _ h).
Qed.

Theorem binder_transfer mode n E u v :
  (exists T, run_binder mode n E u v = ret T) ->
  infer_probe u v = LP.Accept (binder_type u v).
Proof.
  rewrite (knot_binder_relational mode n E nil u v), infer_probe_exact.
  exact (kernel_binder_sound E nil u v).
Qed.

Theorem binder_strict mode n E :
  run_binder mode n E (con left_level) (con right_level) = fail Invalid ParameterMismatch /\
  infer_probe (con left_level) (con right_level) =
    LP.Accept (binder_type (con left_level) (con right_level)).
Proof.
  split.
  - rewrite knot_binder_case. reflexivity.
  - apply infer_probe_exact. apply semantics_iff. exact (proj1 different_verdicts).
Qed.

Theorem repaired_inference fuel u v b :
  patched_equiv fuel u v = Some b ->
  infer_probe u v = if b then LP.Accept (binder_type u v) else LP.Reject LP.TypeMismatch.
Proof. intro h. apply infer_decision. exact (determinate_agreement _ _ _ _ h). Qed.

Theorem mismatch_solution {n} (phi : CNF n) :
  infer_probe (con (small n)) (con (big phi)) = LP.Reject LP.TypeMismatch ->
  forall C, In C phi -> ClauseSat (solution phi) C.
Proof. intro h. apply cnf_solution. apply cnf_negative. now apply cnf_mismatch. Qed.

Theorem repair_cnf {n} (phi : CNF n) fuel b :
  patched_equiv fuel (con (small n)) (con (big phi)) = Some b ->
  (b = true <-> ~ Sat phi) /\ (b = false <-> Sat phi).
Proof.
  intro h. pose proof (determinate_agreement _ _ _ _ h) as e.
  rewrite <- cnf_positive, <- cnf_negative. unfold cnf_decision. rewrite e.
  destruct b; split; split; congruence.
Qed.

Print Assumptions determinate_agreement.
Print Assumptions strict_repair.
Print Assumptions combined_exact.
Print Assumptions binder_transfer.
Print Assumptions binder_strict.
Print Assumptions repaired_inference.
Print Assumptions mismatch_solution.
Print Assumptions repair_cnf.

From Joint Require Import SparseSearch.

(** Fallback using direct evaluation, also independent of the normalizer
    at runtime. No call here needs to construct the list of atoms. *)
Definition bounded fuel u v :=
  match patched_equiv fuel u v with
  | Some b => b
  | None => sparse_eq u v
  end.

Theorem bounded_exact fuel u v : LP.Accept (bounded fuel u v) = decide u v.
Proof.
  unfold bounded. destruct (patched_equiv fuel u v) eqn:h.
  - symmetry. exact (determinate_agreement _ _ _ _ h).
  - apply sparse_eq_exact.
Qed.

Theorem bounded_inference fuel u v :
  infer_probe u v =
    if bounded fuel u v then LP.Accept (binder_type u v) else LP.Reject LP.TypeMismatch.
Proof. apply infer_decision. symmetry. apply bounded_exact. Qed.

Print Assumptions bounded_exact.
Print Assumptions bounded_inference.
