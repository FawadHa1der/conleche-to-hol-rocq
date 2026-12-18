(** Unconditional decisions on raw judgements. In the pinned calculus
    well-formedness of the context is *separate* from the derivability
    of an equation (for instance, the sort rule takes any list G). The
    raw tests below therefore decide the explicit conjunction. *)
From Joint Require Import StratDecSpec StratDecGeneral EquationsCheck EquationsValidation
  StrengthValidate StrengthDecSearch StrengthDecide.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition validate (r : nat -> option bool) (U : nat) (G : list VExpr) n :=
  optAnd (contextRun runGeneral n U G) (r n).

Lemma validate_stable {U G r} :
  (forall n m b, r n = Some b -> n <= m -> r m = Some b) ->
  forall n m b, validate r U G n = Some b -> n <= m -> validate r U G m = Some b.
Proof.
  intros stable n m b h le. unfold validate in *.
  destruct (contextRun runGeneral n U G) as [[|]|] eqn:wc; [| |discriminate].
  - rewrite (@contextRun_stable runGeneral n m U G general_stable le _ wc). exact (stable n m b h le).
  - rewrite (@contextRun_stable runGeneral n m U G general_stable le _ wc). exact h.
Qed.

Lemma validate_complete {U G r P} :
  (VCtxWF E U G -> Settles r P) ->
  Settles (validate r U G) (VCtxWF E U G /\ P).
Proof.
  intro h. exact (settles_and (contextRun_complete general_correct) h).
Qed.

Definition raw_has_type U G x T :=
  validate (fun n => hasTypeRun n U G x T) U G.
Definition raw_defeq_u U G x y :=
  validate (fun n => defEqURun n U G x y) U G.
Definition raw_defeq U G x y T :=
  validate (fun n => defEqRun n U G x y T) U G.

Theorem raw_has_type_exact U G x T n b :
  raw_has_type U G x T n = Some b ->
  (b = true <-> VCtxWF E U G /\ VHasType E U G x T).
Proof.
  exact (settles_sound
    (validate_complete (@runHasType_complete _ general_correct U G x T))
    (validate_stable (fun _ _ _ => runHasType_stable general_stable))).
Qed.

Theorem raw_defeq_u_exact U G x y n b :
  raw_defeq_u U G x y n = Some b ->
  (b = true <-> VCtxWF E U G /\ VIsDefEqU E U G x y).
Proof.
  exact (settles_sound
    (validate_complete (@runDefEqU_complete _ general_correct U G x y))
    (validate_stable (fun _ _ _ => runDefEqU_stable general_stable))).
Qed.

Theorem raw_defeq_exact U G x y T n b :
  raw_defeq U G x y T n = Some b ->
  (b = true <-> VCtxWF E U G /\ VIsDefEq E U G x y T).
Proof.
  exact (settles_sound
    (validate_complete (@runDefEq_complete _ general_correct U G x y T))
    (validate_stable (fun _ _ _ => runDefEq_stable general_stable))).
Qed.

Definition raw_has_type_dec U G x T :
  {VCtxWF E U G /\ VHasType E U G x T} + {~ (VCtxWF E U G /\ VHasType E U G x T)} :=
  settles_dec (validate_complete (@runHasType_complete _ general_correct U G x T))
    (validate_stable (fun _ _ _ => runHasType_stable general_stable)).

Definition raw_defeq_u_dec U G x y :
  {VCtxWF E U G /\ VIsDefEqU E U G x y} + {~ (VCtxWF E U G /\ VIsDefEqU E U G x y)} :=
  settles_dec (validate_complete (@runDefEqU_complete _ general_correct U G x y))
    (validate_stable (fun _ _ _ => runDefEqU_stable general_stable)).

Definition raw_defeq_dec U G x y T :
  {VCtxWF E U G /\ VIsDefEq E U G x y T} + {~ (VCtxWF E U G /\ VIsDefEq E U G x y T)} :=
  settles_dec (validate_complete (@runDefEq_complete _ general_correct U G x y T))
    (validate_stable (fun _ _ _ => runDefEq_stable general_stable)).

Print Assumptions raw_has_type_exact.
Print Assumptions raw_defeq_u_exact.
Print Assumptions raw_defeq_exact.
Print Assumptions raw_has_type_dec.
Print Assumptions raw_defeq_u_dec.
Print Assumptions raw_defeq_dec.
