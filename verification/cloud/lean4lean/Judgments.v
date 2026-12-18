(** Three relations on the very same closed sorts.
    Positive cache answers refine semantic equality. Taking their
    transitive closure changes both the cache contract and DefEq. *)
From Stdlib Require Import List ZArith.
From ConLeche Require Import Syntax SetTheory LevelCompare Semantics Kernel
  CachedMap CachedState CachedLevels BlockInstall X64Words.
From Joint Require Import UniverseBridge EveryName RelationalProbe Triangle ProductBoundary.
Import ListNotations UniverseCompare BlockInstallation CachedState CachedLevels.
Unset Implicit Arguments.

Definition a := con left_level.
Definition b := con mid_level.
Definition c := con right_level.

Theorem kernel_triangle E G :
  DefEq E G (ESort a) (ESort b) /\
  DefEq E G (ESort b) (ESort c) /\
  ~ DefEq E G (ESort a) (ESort c).
Proof.
  repeat rewrite defeq_sorts_iff.
  split; [left; reflexivity|]. split; [left; reflexivity|].
  intros [h|h]; discriminate.
Qed.

Theorem cache_path s : Valid s ->
  exists s1 s2 s3,
    isEquivLM a b s = ret (Some true, s1) /\
    isEquivLM b c s1 = ret (Some true, s2) /\
    isEquivLM a c s2 = ret (Some false, s3) /\ Valid s3.
Proof.
  intro h. destruct (correct a b s h) as [s1 [x h1]].
  destruct (correct b c s1 h1) as [s2 [y h2]].
  destruct (correct a c s2 h2) as [s3 [z h3]].
  exists s1,s2,s3. exact (conj x (conj y (conj z h3))).
Qed.

Theorem invalid_transitive_insert m :
  ~ EqValid (CachedMap.put levelPairDec m (a,c) true).
Proof.
  intro h. unfold EqValid, CachedMap.Valid in h. inversion h as [|? ? bad _].
  discriminate bad.
Qed.

Theorem cache_positive s u v out :
  Valid s -> isEquivLM u v s = ret (Some true, out) -> decide u v = LP.Accept true.
Proof.
  intros h e. apply con_success. symmetry. exact (proj1 (preserves u v s _ out h e)).
Qed.

(** The predicate on replies in AguaLLevelEquivZeroContract.v, unfolded.
    No assumptions about a worker reaching it or executing instructions. *)
Theorem zero_reply (returned : list X64Words.word) u :
  (exists reply, returned = [reply] /\ (reply = X64Words.W 2 <-> isEquiv u LZero = Some true))
  <->
  (exists reply, returned = [reply] /\ (reply = X64Words.W 2 <-> decide u LZero = LP.Accept true)).
Proof.
  split; intros [r [e h]]; exists r; split; [exact e| |exact e|].
  - rewrite <- (con_zero u). exact h.
  - rewrite (con_zero u). exact h.
Qed.

Section Model.
Context {V : Type} {ST : SetTheory V}.
Existing Instance ST.
Variable (E : Env) (m : EnvModel E).

(** Empty term context rules out a vacuous universal over environments. *)
Theorem sort_semantics u v :
  (forall phi, DefEqSem m phi [] (ESort u) (ESort v)) <->
  decide u v = LP.Accept true.
Proof.
  rewrite decision_exact. split.
  - intros h phi. apply typeU_injective.
    apply (h phi (fun _ => SetTheory.empty) I I I); apply IsTy_ne_pt; apply IsTy_typeU.
  - intros h phi rho _ _ _ _ _. cbn [interp]. now rewrite h.
Qed.

Theorem sort_countermodel u v :
  decide u v = LP.Accept false ->
  ~ DefEqSem m (witness u v) [] (ESort u) (ESort v).
Proof.
  intros test bad. apply (decision_negative u v test). apply typeU_injective.
  apply (bad (fun _ => SetTheory.empty) I I I); apply IsTy_ne_pt; apply IsTy_typeU.
Qed.

Theorem strict_gap :
  (forall phi, DefEqSem m phi [] (ESort a) (ESort c)) /\
  ~ DefEq E [] (ESort a) (ESort c).
Proof.
  split; [|exact (proj2 (proj2 (kernel_triangle E [])))].
  apply sort_semantics. apply decision_exact. unfold a, c.
  apply semantics_iff. exact (proj1 different_verdicts).
Qed.
End Model.

Print Assumptions kernel_triangle.
Print Assumptions cache_path.
Print Assumptions invalid_transitive_insert.
Print Assumptions cache_positive.
Print Assumptions zero_reply.
Print Assumptions sort_semantics.
Print Assumptions sort_countermodel.
Print Assumptions strict_gap.
