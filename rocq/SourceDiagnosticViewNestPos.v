(** The complete fuelled positivity walk has identical errors, recorded
    constructor state and cache state at pointwise equal views. *)
From ConLeche Require Import Syntax BlockPositivity SourceIndex SourceNestContextTwin
 SourceDiagnosticPositivity SourceDiagnosticPointwise SourceDiagnosticViewBlockOps SourceDiagnosticViewNestFields SourceDiagnosticViewNestContainer.
Unset Implicit Arguments.
Module SourceDiagnosticViewNestPos.
Import BlockPositivity SourceDiagnosticPositivity SourceDiagnosticPointwise.
Theorem walk p q a b ctxA ctxB:
 SourceDiagnosticViewBlockOps.Equal p q->SourceNestContextTwin.Equal ctxA ctxB->forall fuel,
 SourceDiagnosticViewNestFields.Walks(nestPos p a ctxA fuel)(nestPos q b ctxB fuel).
Proof.
 intros Ops Ctx fuel;induction fuel as[|fuel IH];intros prog dep kb e st;[apply reflexive|].
 cbn[nestPos];apply bind_same;[apply(SourceDiagnosticViewBlockOps.normal p q Ops)|intro w].
 rewrite(SourceNestContextTwin.names ctxA ctxB Ctx),(SourceNestContextTwin.num_params ctxA ctxB Ctx),
 (SourceNestContextTwin.hi ctxA ctxB Ctx).
 destruct(negb(nestOcc(ctxNames ctxB)(ctxNumParams ctxB)(hiAt ctxB(List.length prog))w));[apply reflexive|].
 destruct w;cbn[getAppFn getAppArgs];try apply reflexive.
 all: try (apply bind_same;[apply reflexive|intro];apply bind_same;[apply IH|intro;apply reflexive]).
 all: repeat match goal with
 | |-context[match getAppFn ?e with _=>_ end]=>destruct(getAppFn e)
 end;try apply reflexive.
 all: repeat first[rewrite(SourceNestContextTwin.hole ctxA ctxB Ctx)|
   rewrite(SourceNestContextTwin.arity ctxA ctxB Ctx)|rewrite(SourceNestContextTwin.hi ctxA ctxB Ctx)|
   rewrite(SourceNestContextTwin.num_params ctxA ctxB Ctx)];try apply reflexive.
 all: try(apply bind_same;[apply reflexive|intro h];
   repeat first[rewrite(SourceNestContextTwin.arity ctxA ctxB Ctx)|rewrite(SourceNestContextTwin.hi ctxA ctxB Ctx)|
     rewrite(SourceNestContextTwin.num_params ctxA ctxB Ctx)];apply reflexive).
 all: apply bind_same;[apply reflexive|intro];apply bind_same;
 [apply SourceDiagnosticViewNestContainer.container;[exact Ops|exact Ctx|exact IH]|intro;apply reflexive].
Qed.
End SourceDiagnosticViewNestPos.
Print Assumptions SourceDiagnosticViewNestPos.walk.
