(** All eight WF native fast paths follow from persistent accepted
    characteristic certificates and the structural certificate invariant. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics CoreNative CoreLiterals LiteralSound
  NatOperationChecks NatEquationInvariant NatRecurrenceValues NatRecurrenceGround NatWfInvariant
  NatWfGroundContext NatWfDivMod NatWfGcdShift NatWfBits.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfGround.
Import CoreNative CoreLiterals NatOperationChecks.
Section Ground.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Hypothesis structural : NatEquationInvariant.Certified env (em_cval m).
Hypothesis wf : NatWfInvariant.Certified env (em_cval m).
Theorem values : forall c, Name_mem c natOpWfNames=true -> natOpStored env c=true ->
  forall a b out, natOpResult c a b=Some out -> forall rho,
  WellDenoted (em_cval m) env phi rho out /\
  interp (em_cval m) env phi rho (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b)))=
  interp (em_cval m) env phi rho out.
Proof.
  intros c hc he a b out hr rho.
  pose proof (NatWfGroundContext.nat_supported env m phi wf c hc he) as hn.
  unfold natOpWfNames,natDivModNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c.
  - change (Some (ELit (LitNat (a/b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfDivMod.division env m phi structural wf he a b).
  - change (Some (ELit (LitNat (a mod b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfDivMod.modulo env m phi structural wf he a b).
  - change (Some (ELit (LitNat (Nat.gcd a b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfGcdShift.gcd env m phi structural wf he a b).
  - change (Some (ELit (LitNat (Nat.land a b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfBits.land env m phi structural wf he a b).
  - change (Some (ELit (LitNat (Nat.lor a b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfBits.lor env m phi structural wf he a b).
  - change (Some (ELit (LitNat (Nat.lxor a b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfBits.xor env m phi structural wf he a b).
  - change (Some (ELit (LitNat (Nat.shiftl a b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfGcdShift.shift_left env m phi structural wf he a b).
  - change (Some (ELit (LitNat (Nat.shiftr a b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + exact (NatWfGcdShift.shift_right env m phi structural wf he a b).
Qed.
End Ground.
End NatWfGround.
Print Assumptions NatWfGround.values.
