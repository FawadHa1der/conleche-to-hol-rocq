(** A model of the entire reconstructed history including its computation
    rule. Testing the proposed function at the empty graph is enough. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory InjectivityPreservation.
From Joint Require Import SparseGraph SparseUniverse ConstantGraph.
From Joint Require Singleton HiddenGraph SparseSound.
From Reach Require Import Positive Read.
From Reach Require Switch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation sorts := HiddenGraph.sorts.
Local Abbreviation empty := HiddenGraph.empty.
Definition meaning a us :=
  if name_eqb a F then Switch.operator (sorts (vlevel_inst us (VLParam 0)))
  else if name_eqb a Singleton.maker then Switch.mk else Switch.B.

Lemma cases a ci : venv_constants model a = Some ci ->
  (a = F /\ ci = Build_VConstant 1 (recTy (VLParam 0))) \/
  (a = Singleton.maker /\ ci = cSig) \/ (a = Singleton.owner /\ ci = bSig).
Proof.
  intro found.
  change ((if name_eqb a F then Some (Build_VConstant 1 (recTy (VLParam 0)))
    else if name_eqb a Singleton.maker then Some cSig
    else if name_eqb a Singleton.owner then Some bSig else None) = Some ci) in found.
  destruct (name_eqb a F) eqn:e.
  - injection found as <-. left. exact (conj (name_eqb_eq _ _ e) eq_refl).
  - destruct (name_eqb a Singleton.maker) eqn:k.
    + injection found as <-. right. left. exact (conj (name_eqb_eq _ _ k) eq_refl).
    + destruct (name_eqb a Singleton.owner) eqn:b; [|discriminate].
      injection found as <-. right. right. exact (conj (name_eqb_eq _ _ b) eq_refl).
Qed.

Theorem constants : ConstantGraph.signature sorts meaning model.
Proof.
  intros J a ci us vs k _ _ _ levels s.
  destruct (cases k) as [[-> ->]|[[-> ->]|[-> ->]]].
  - split.
    + unfold meaning, HiddenGraph.sorts. rewrite !vlevel_inst_eval, (HiddenGraph.args_eq levels).
      apply eqv_refl.
    + exact (Switch.operator_el (sorts (vlevel_inst us (VLParam 0)))).
  - split; [apply eqv_refl|exact Switch.mk_el].
  - split; [apply eqv_refl|exact (u_sort 0 0)].
Qed.

Lemma computation ks G : length ks = 1 ->
  let df := rule 1 (VLParam 0) in
  ConstantGraph.Valid sorts meaning G (vinstL ks (vdf_lhs df))
    (vinstL ks (vdf_rhs df)) (vinstL ks (vdf_type df)).
Proof.
  intros len df s g. unfold df.
  cbn [rule vdf_lhs bind call vinstL]. rewrite (map_vlevel_inst_params len).
  set (S := sorts (vlevel_inst ks (VLParam 0))).
  assert (lhs : eqv (Switch.abstract S
    (fun m f p => app (app (app (Switch.operator S) m) f) (app Switch.mk p))) (Switch.rhs S)).
  { apply Switch.abstract_eq. intros m f p hm hf hp. exact (@Switch.iota S m f p hm hf hp). }
  assert (rhs : eqv (Switch.abstract S (fun _ f p => app f p)) (Switch.rhs S)).
  { apply Switch.abstract_eq. intros; apply eqv_refl. }
  split; [exact (eqv_trans lhs (eqv_sym rhs))|].
  exact (El_congr (eqv_refl _) (eqv_sym lhs) (Switch.abstract_el S)).
Qed.

Theorem equations : ConstantGraph.rules sorts meaning model.
Proof.
  intros J G d ks [->|[]] _ len. exact (@computation ks G len).
Qed.

Definition zero : Assignment := fun _ => empty.
Lemma marker : sorts u1 (ty atom).
Proof. right. split; [exact (Nat.lt_0_succ 0)|constructor]. Qed.

Lemma zero_case : eqv (denote sorts meaning (push zero empty) (observe (VBVar 0))) empty.
Proof.
  exact (@Switch.operator_empty (sorts u4) (denote sorts meaning (push zero empty) motive0)
    (denote sorts meaning (push zero empty) minor0)).
Qed.

Theorem impossible : ~VHasType model 0 [] value target.
Proof.
  intro h.
  pose proof (proj2 (ConstantGraph.sound HiddenGraph.hierarchy constants equations h (s:=zero) I)) as typed.
  pose proof (app_el (@ConstantGraph.denote_cont sorts meaning zero (observe (VBVar 0)))
    typed (SparseSound.empty_el _)) as at_zero.
  assert (token : app (denote sorts meaning zero value) empty (ty atom)).
  { exists []. split; [intros t h'; contradiction|].
    split; [intros t h'; contradiction|exact marker]. }
  exact (proj1 (zero_case (ty (ty atom))) (proj1 at_zero _ token)).
Qed.

Print Assumptions cases.
Print Assumptions constants.
Print Assumptions computation.
Print Assumptions equations.
Print Assumptions marker.
Print Assumptions zero_case.
Print Assumptions impossible.
