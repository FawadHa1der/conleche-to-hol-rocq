(** The runtime native capabilities follow from accepted structural
    certificates. The eight WF operations retain their separate pin/value
    obligation; they are not silently given structural recurrence laws. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics CoreNative
  NatOperationChecks NatEquationInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCertifiedNat.
Import CoreNative NatOperationChecks.
Lemma binary_partition : forall c, Name_mem c binaryNames=true ->
  Name_mem c natOpNames=true \/ Name_mem c natOpWfNames=true.
Proof.
  intros c hc; unfold binaryNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; vm_compute; auto.
Qed.
Section Capabilities.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Hypothesis certified : NatEquationInvariant.Certified env (em_cval m).
Hypothesis wf_pins : forall c, Name_mem c natOpWfNames=true -> natOpStored env c=true ->
  natOpGuard env c=true /\ natOpStoredOk env c=true.
Hypothesis wf_values : forall c, Name_mem c natOpWfNames=true -> natOpStored env c=true ->
  forall a b out, natOpResult c a b=Some out -> forall rho,
  WellDenoted (em_cval m) env phi rho out /\
  interp (em_cval m) env phi rho (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b)))=
  interp (em_cval m) env phi rho out.
Theorem pins : forall c, Name_mem c binaryNames=true -> natOpStored env c=true ->
  natOpGuard env c=true /\ natOpStoredOk env c=true.
Proof.
  intros c hc hs; destruct (binary_partition c hc) as [hstruct|hwf]; [|apply wf_pins; assumption].
  destruct (certified phi c hstruct hs) as [hg [hp he]]; split; [exact hg|].
  apply forallb_forall with (x:=c) in hp; [exact hp|apply structural_self_dependency; exact hstruct].
Qed.
Theorem values : forall c, Name_mem c binaryNames=true -> natOpStored env c=true ->
  forall a b out, natOpResult c a b=Some out -> forall rho,
  WellDenoted (em_cval m) env phi rho out /\
  interp (em_cval m) env phi rho (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b)))=
  interp (em_cval m) env phi rho out.
Proof.
  intros c hc hs a b out hr rho; destruct (binary_partition c hc) as [hstruct|hwf].
  - exact (NatEquationInvariant.ground env m certified phi c a b out hstruct hc hs hr rho).
  - exact (wf_values c hwf hs a b out hr rho).
Qed.
End Capabilities.
End SourceCertifiedNat.
Print Assumptions SourceCertifiedNat.pins.
Print Assumptions SourceCertifiedNat.values.
