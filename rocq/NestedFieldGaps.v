(** Full nested positivity preserves absent member coordinates before any
    semantic checker model is installed. Only the actual source knot's
    syntactic frame and gap preservation are used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation SourceFrame
  ParameterContextBridge NestedPosDeriv NestedPosShape HoleGapPreservation FlatFieldGaps.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFieldGaps.
Import BlockInstallation BlockPositivity NestedPositivity MajorPreparation SourceFrame HoleGapPreservation FlatFieldGaps.
Section Walk.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal_frame:forall d e nf,Frame d e->opWhnf ops env d e=ret nf->Frame d nf.
Hypothesis normal_gap:forall p d e nf,p<d->Gap p e->Frame d e->opWhnf ops env d e=ret nf->Gap p nf.
Definition Result j:=match j with
  |field prog d kb e kind nf=>forall p,p<d->Gap p e->Frame d e->Gap p nf
  |tele prog base n j cur kinds fields res=>forall p,p<base+j->PrefixGaps n p cur->Frame(base+j)cur->Forall(Gap p)fields
  |_=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j.
Proof.
  intros j trees deriv;induction deriv;cbn[Result]in *;try exact I.
  - intros p lower gap framed;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);
      [exact(normal_gap p dep e w lower gap framed H)|exact gap].
  - intros p lower gap framed.
    pose proof(normal_frame _ _ _ framed H)as pi;pose proof(normal_gap _ _ _ _ lower gap framed H)as gap_pi.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ pi)as[a_frame[b_scope[b_bound b_leaves]]].
    destruct(gap_parts _ _ _ gap_pi)as[gap_a gap_b].
    pose proof(IHderiv p ltac:(lia)(gap_instantiate _ _ _ p gap_b(gap_fvar p dep a ltac:(lia)gap_a))
      (frame_open dep a b a_frame b_scope b_bound b_leaves))as gap_nf.
    intros i ty inside;apply in_app_iff in inside as[inside|inside];
      [exact(gap_a i ty inside)|exact(gap_abstract nb p dep 0 gap_nf i ty inside)].
  - intros p lower gap framed;exact(normal_gap _ _ _ _ lower gap framed H).
  - intros p lower gap framed;exact(normal_gap _ _ _ _ lower gap framed H).
  - intros p lower gap framed;exact(normal_gap _ _ _ _ lower gap framed H).
  - intros p lower gap framed;exact(normal_gap _ _ _ _ lower gap framed H).
  - intros;constructor.
  - intros p lower[gap_a gap_b]framed.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ framed)as[a_frame[b_scope[b_bound b_leaves]]].
    constructor;[exact(IHderiv1 p lower gap_a a_frame)|].
    apply(IHderiv2 p);[lia| |].
    + apply(prefix_instantiate nf b p(EFVar(base+j)a)0 gap_b(gap_fvar p(base+j)a ltac:(lia)gap_a)).
    + replace(base+S j)with(S(base+j))by lia;exact(frame_open _ _ _ a_frame b_scope b_bound b_leaves).
Qed.
End Walk.
End NestedFieldGaps.
Print Assumptions NestedFieldGaps.derived.
