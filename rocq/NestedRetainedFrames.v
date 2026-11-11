(** Full keyed positivity preserves hereditary source leaves while
    rebuilding the retained telescope, including nested container fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourceFrame
  ParameterContextBridge NormalSourceFrames.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRetainedFrames.
Import BlockInstallation BlockPositivity NestedPositivity SourceFrame.
Section Walk.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal:forall d e out,opWhnf ops env d e=ret out->Frame d e->Frame d out/\LeavesSub out e.
Definition Result j:=match j with
  |field prog d kb e kind nf=>Frame d e->Frame d nf/\LeavesSub nf e
  |tele prog base nf j cur kinds fields res=>Frame(base+j)cur->
    Frame(base+j)(closeTelescope fields(base+j)res)/\LeavesSub(closeTelescope fields(base+j)res)cur
  |_=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j.
Proof.
  intros j trees deriv;induction deriv;cbn[Result]in *;try exact I.
  - intro framed;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);
      [exact(normal _ _ _ H framed)|split;[exact framed|apply leaves_sub_refl]].
  - intro framed;destruct(normal _ _ _ H framed)as[pi sub].
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ pi)as[a_frame[b_scope[b_bound b_leaves]]].
    destruct(IHderiv(frame_open _ _ _ a_frame b_scope b_bound b_leaves))as[body_frame body_sub].
    split;[exact(frame_inferred_pi dep a nb a_frame body_frame)|].
    eapply leaves_sub_trans;[exact(NormalSourceFrames.rebuilt_leaves dep a b a nb pi body_frame(leaves_sub_refl a)body_sub)|exact sub].
  - intros framed;exact(normal _ _ _ H framed).
  - intros framed;exact(normal _ _ _ H framed).
  - intros framed;exact(normal _ _ _ H framed).
  - intros framed;exact(normal _ _ _ H framed).
  - intro framed;split;[exact framed|apply leaves_sub_refl].
  - intro framed;destruct(ParameterContextBridge.frame_pi_parts _ _ _ framed)as[a_frame[b_scope[b_bound b_leaves]]].
    destruct(IHderiv1 a_frame)as[nf_frame nf_sub].
    replace(base+S j)with(S(base+j))in IHderiv2 by lia.
    destruct(IHderiv2(frame_open _ _ _ a_frame b_scope b_bound b_leaves))as[tail_frame tail_sub].
    cbn[closeTelescope];split;[apply frame_inferred_pi;assumption|].
    exact(NormalSourceFrames.rebuilt_leaves(base+j)a b nd _ framed tail_frame nf_sub tail_sub).
Qed.
End Walk.
End NestedRetainedFrames.
Print Assumptions NestedRetainedFrames.derived.
