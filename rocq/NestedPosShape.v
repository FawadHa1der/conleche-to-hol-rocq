(** Output shape for every branch of the full keyed positivity judgment.
    Ordinary outputs contain no block/hole occurrence; an empty frame
    stack cannot produce InProgress. Actual whnf frame preservation also
    preserves the full annotated source frame through field normalization. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame
  ParameterContextBridge FieldInvariants NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPosShape.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Shape.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition OrdinaryOutput j:=match j with
  |field prog dep kb e kind nf=>kind=Ordinary->
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))nf=false
  |_=>True end.
Theorem ordinary:forall j ts,PosD ops env ctx j ts->OrdinaryOutput j.
Proof.
  intros j ts deriv;induction deriv;cbn[OrdinaryOutput];try exact I.
  - intros _;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e)eqn:occ;assumption.
  - intro ordinary;cbn[nestOcc];rewrite H1;cbn.
    apply ConstructorFieldInvariants.nestOcc_abstract_false;apply IHderiv;exact ordinary.
  - destruct(kb=?0);discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
Qed.
Definition EmptyOutput j:=match j with
  |field prog dep kb e kind nf=>prog=[]->kind<>InProgress
  |_=>True end.
Theorem empty_stack:forall j ts,PosD ops env ctx j ts->EmptyOutput j.
Proof.
  intros j ts deriv;induction deriv;cbn[EmptyOutput];try exact I.
  - discriminate.
  - exact IHderiv.
  - destruct(kb=?0);discriminate.
  - intro empty;subst prog;cbn[length]in *;lia.
  - discriminate.
  - discriminate.
Qed.
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->
  SourceFrame.Frame dep e->SourceFrame.Frame dep nf.
Definition FramedOutput j:=match j with
  |field prog dep kb e kind nf=>SourceFrame.Frame dep e->SourceFrame.Frame dep nf
  |_=>True end.
Theorem framed:forall j ts,PosD ops env ctx j ts->FramedOutput j.
Proof.
  intros j ts deriv;induction deriv;cbn[FramedOutput];try exact I.
  - intro frame;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);
      [exact(normal dep e w H frame)|exact frame].
  - intro frame;pose proof(normal dep e(EForall a b)H frame)as pi.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ pi)as[head[scope[bound leaves]]].
    apply SourceFrame.frame_inferred_pi;[exact head|apply IHderiv].
    exact(SourceFrame.frame_open dep a b head scope bound leaves).
  - intro frame;exact(normal dep e w H frame).
  - intro frame;exact(normal dep e w H frame).
  - intro frame;exact(normal dep e w H frame).
  - intro frame;exact(normal dep e w H frame).
Qed.
Theorem field_shape:forall prog dep kb e kind nf ts,
  PosD ops env ctx(field prog dep kb e kind nf)ts->SourceFrame.Frame dep e->
  SourceFrame.Frame dep nf /\
  (kind=Ordinary->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))nf=false) /\
  (prog=[]->kind<>InProgress).
Proof.
  intros prog dep kb e kind nf ts deriv frame;split;[exact(framed _ _ deriv frame)|].
  exact(conj(ordinary _ _ deriv)(empty_stack _ _ deriv)).
Qed.
Fixpoint FieldsFrame dep fields:=match fields with
  |[]=>True|ty::rest=>SourceFrame.Frame dep ty /\ FieldsFrame(S dep)rest end.
Definition TelescopeOutput j:=match j with
  |tele prog base nf j cur kinds fields res=>SourceFrame.Frame(base+j)cur->
    FieldsFrame(base+j)fields /\ SourceFrame.Frame(base+j+nf)res /\
    length kinds=nf /\ length fields=nf
  |_=>True end.
Theorem telescope:forall j ts,PosD ops env ctx j ts->TelescopeOutput j.
Proof.
  intros j ts deriv;induction deriv;cbn[TelescopeOutput];try exact I.
  - intro frame;rewrite Nat.add_0_r;exact(conj I(conj frame(conj eq_refl eq_refl))).
  - intro frame.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ frame)as[head[scope[bound leaves]]].
    pose proof(SourceFrame.frame_open(base+j)a b head scope bound leaves)as opened.
    replace(S(base+j))with(base+S j)in opened by lia.
    destruct(IHderiv2 opened)as[fields[result[kinds count]]].
    split.
    + split;[exact(framed _ _ deriv1 head)|replace(S(base+j))with(base+S j)by lia;exact fields].
    + split;[replace(base+j+S nf)with(base+S j+nf)by lia;exact result|].
      cbn[length];split;f_equal;assumption.
Qed.
End Shape.
End NestedPosShape.
Print Assumptions NestedPosShape.field_shape.
Print Assumptions NestedPosShape.telescope.
