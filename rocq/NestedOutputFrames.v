(** The complete positivity output telescope is framed using only frame
    preservation of its actual whnf calls. No leaf-subset or semantic
    callback theorem is needed for absolute-sort literal validation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedPosShape
  SourceFrame ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module NestedOutputFrames.
Import BlockInstallation BlockPositivity NestedPositivity SourceFrame.
Section Walk.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal:forall d e out,opWhnf ops env d e=ret out->Frame d e->Frame d out.
Definition Result j:=match j with
 |tele _ base _ j cur _ fields res=>Frame(base+j)cur->Frame(base+j)(closeTelescope fields(base+j)res)
 |_=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j.
Proof.
  intros j trees deriv;induction deriv;cbn[Result];try exact I.
  - intros;assumption.
  - intro framed;destruct(ParameterContextBridge.frame_pi_parts _ _ _ framed)as[a_frame[b_scope[b_bound b_leaves]]].
    pose proof(NestedPosShape.framed ops env ctx normal _ _ deriv1 a_frame)as nf_frame.
    cbn[Result]in IHderiv2;replace(base+S j)with(S(base+j))in IHderiv2 by lia.
    pose proof(IHderiv2(frame_open _ _ _ a_frame b_scope b_bound b_leaves))as tail_frame.
    cbn[closeTelescope];apply frame_inferred_pi;assumption.
Qed.
End Walk.
End NestedOutputFrames.
Print Assumptions NestedOutputFrames.derived.
