(** The natural-number value towers from SetModel/Value.lean.
    All set-theoretic operations and laws are derived from the primitive
    foundation through [fromCore]. No independent infinity or recursion
    assumption is added. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega.
Set Implicit Arguments.

Module NatValues.
Module O := Ordinals.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation N := (O.omega C M).
Local Notation Z := (P.empty C M).
Local Notation succ := (O.vsucc C).

Lemma pt_not_mem_omega : ~ P.pt C M ∈ N.
Proof.
  intro hp; apply (O.mem_omega_iff M H) in hp as [k hk].
  destruct k as [|k].
  - exact (P.pt_ne_empty M H hk).
  - assert (hz : Z ∈ O.vnat C M (S k)).
    { change (O.vnat C M 0 ∈ O.vnat C M (S k)).
      apply (O.vnat_mem_of_lt M H); lia. }
    rewrite <- hk in hz. apply (P.mem_pt M H) in hz.
    pose proof (P.empty_mem_tag M H) as htag.
    rewrite <- hz in htag. exact (P.not_mem_empty M H Z htag).
Qed.

Lemma strict_omega : @Strict V ST N.
Proof.
  split; [|exact pt_not_mem_omega].
  intro heq.
  pose proof (O.empty_mem_omega M H) as hz.
  pose proof (O.vsucc_mem_omega M H Z hz) as hs.
  rewrite heq in hz, hs.
  pose proof (P.pt_subsingleton M H _ _ hz hs) as hzs.
  exact (O.vsucc_ne_empty M H Z (eq_sym hzs)).
Qed.
Lemma IsTy_omega : @IsTy V ST N.
Proof. right; exact strict_omega. Qed.
Lemma omega_mem_typeU : forall u, u <> 0 -> N ∈ typeU u.
Proof.
  intros u hu; apply (proj2 (@mem_typeU_pos V ST u N hu)).
  split; [exact (@O.omega_mem_tg V C M H u hu)|exact IsTy_omega].
Qed.

Definition natSuccV := lamV N succ.
Lemma natSuccV_app : forall n, n ∈ N -> app natSuccV n = succ n.
Proof. intros n hn; apply (@app_lamV V ST succ N n hn). Qed.
Lemma natSuccV_mem : natSuccV ∈ piV N (fun _ => N).
Proof.
  apply (@lamV_mem V ST N succ (fun _ => N)).
  - intros n hn; exact (O.vsucc_mem_omega M H n hn).
  - intros; exact IsTy_omega.
Qed.
Lemma natSuccV_eq_graph : natSuccV = P.graph C succ N.
Proof.
  apply (@lamV_false V ST N succ).
  intro hp; pose proof (hp Z (O.empty_mem_omega M H)) as heq.
  change (succ Z = P.pt C M) in heq.
  apply pt_not_mem_omega; rewrite <- heq.
  apply (O.vsucc_mem_omega M H), (O.empty_mem_omega M H).
Qed.

Definition natMotiveSpace u := piV N (fun _ => typeU u).
Definition natStepSpace motive :=
  piV N (fun n => piV (app motive n) (fun _ => app motive (succ n))).
Definition natRecV u := lamV (natMotiveSpace u) (fun motive =>
  lamV (app motive Z) (fun z => lamV (natStepSpace motive) (fun s =>
    lamV N (fun n => O.natrec C M z s n)))).
Definition natRecType u := piV (natMotiveSpace u) (fun motive =>
  piV (app motive Z) (fun _ => piV (natStepSpace motive) (fun _ =>
    piV N (fun n => app motive n)))).

Lemma natMotive_apply : forall u motive n,
  motive ∈ natMotiveSpace u -> n ∈ N -> app motive n ∈ typeU u.
Proof. intros u motive n hm hn; exact (@app_mem_piV V ST N motive n (fun _ => typeU u) hm hn). Qed.
Lemma natStep_apply : forall motive s n ih,
  s ∈ natStepSpace motive -> n ∈ N -> ih ∈ app motive n ->
  app (app s n) ih ∈ app motive (succ n).
Proof.
  intros motive s n ih hs hn hih.
  pose proof (@app_mem_piV V ST N s n
    (fun k => piV (app motive k) (fun _ => app motive (succ k))) hs hn) as hs'.
  exact (@app_mem_piV V ST (app motive n) (app s n) ih
    (fun _ => app motive (succ n)) hs' hih).
Qed.
Lemma natRecV_mem_fibre : forall motive z s n,
  z ∈ app motive Z -> s ∈ natStepSpace motive -> n ∈ N ->
  O.natrec C M z s n ∈ app motive n.
Proof.
  intros motive z s n hz hs hn; apply (@O.natrec_typed V C M H motive z s hz); [|exact hn].
  intros k hk ih hih; exact (@natStep_apply motive s k ih hs hk hih).
Qed.
Lemma natRecV_app : forall u motive z s n,
  motive ∈ natMotiveSpace u -> z ∈ app motive Z ->
  s ∈ natStepSpace motive -> n ∈ N ->
  app (app (app (app (natRecV u) motive) z) s) n = O.natrec C M z s n.
Proof.
  intros u motive z s n hm hz hs hn; unfold natRecV.
  rewrite (@app_lamV V ST _ _ _ hm), (@app_lamV V ST _ _ _ hz),
    (@app_lamV V ST _ _ _ hs), (@app_lamV V ST _ _ _ hn); reflexivity.
Qed.
Lemma natRecV_mem : forall u, natRecV u ∈ natRecType u.
Proof.
  intro u; unfold natRecV, natRecType.
  apply (@lamV_mem V ST); [intros motive hm|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros z hz|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros s hs|intros; apply IsTy_piV].
  apply (@lamV_mem V ST).
  - intros n hn; exact (@natRecV_mem_fibre motive z s n hz hs hn).
  - intros n hn; exact (@IsTy_of_mem_typeU V ST u (app motive n) (@natMotive_apply u motive n hm hn)).
Qed.

(** The actual recursor computation equations, including the recursive
    successor call. These will be used for constructor-directed iota. *)
Lemma natRecV_zero : forall u motive z s,
  motive ∈ natMotiveSpace u -> z ∈ app motive Z -> s ∈ natStepSpace motive ->
  app (app (app (app (natRecV u) motive) z) s) Z = z.
Proof.
  intros; rewrite natRecV_app; auto using O.empty_mem_omega.
  apply (O.natrec_empty M H).
Qed.
Lemma natRecV_succ : forall u motive z s n,
  motive ∈ natMotiveSpace u -> z ∈ app motive Z ->
  s ∈ natStepSpace motive -> n ∈ N ->
  app (app (app (app (natRecV u) motive) z) s) (app natSuccV n) =
    app (app s n) (app (app (app (app (natRecV u) motive) z) s) n).
Proof.
  intros u motive z s n hm hz hs hn.
  rewrite natSuccV_app by exact hn.
  rewrite !natRecV_app; auto using O.vsucc_mem_omega.
  apply (@O.natrec_vsucc V C M H z s n hn).
Qed.

End Derived.
End NatValues.
Print Assumptions NatValues.natRecV_mem.
Print Assumptions NatValues.natRecV_zero.
Print Assumptions NatValues.natRecV_succ.
