(** Complete full and hereditary-IO rich inference-body congruence.
    Exact rejections and successor cache states agree at equal views. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticInference
 SourceDiagnosticPointwise SourceDiagnosticViewReads CachedViewGuards SourceDiagnosticViewProjection SourceDiagnosticViewSpine SourceDiagnosticViewBinders.
Unset Implicit Arguments.
Module SourceDiagnosticViewInference.
Import SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem selected full d e:Same(SourceDiagnosticInference.selected full p d e)(SourceDiagnosticInference.selected full q d e).
Proof. destruct full;[exact(infer p q Calls d e)|exact(infer_io p q Calls d e)]. Qed.
Theorem application full d e:Same(SourceDiagnosticInference.application full p d e)(SourceDiagnosticInference.application full q d e).
Proof.
 unfold SourceDiagnosticInference.application;apply bind_same;[apply selected|intro tf].
 apply SourceDiagnosticViewSpine.spine;exact Calls.
Qed.
Theorem projection full d sn i pe:Same(SourceDiagnosticInference.projection full p a d sn i pe)(SourceDiagnosticInference.projection full q b d sn i pe).
Proof.
 unfold SourceDiagnosticInference.projection;apply bind_same;[apply selected|intro te].
 apply bind_same;[exact(normal p q Calls d te)|intro w].
 rewrite(SourceDiagnosticViewProjection.inference a b Read Table);apply reflexive.
Qed.
Theorem let_value full d ty v body:Same(SourceDiagnosticInference.letValue full p d ty v body)(SourceDiagnosticInference.letValue full q d ty v body).
Proof.
 assert(Tail:Same(SourceDiagnosticState.SourceDiagnosticState.bind(SourceDiagnosticSyntax.SourceDiagnosticSyntax.inst1 body v 0)(SourceDiagnosticInference.selected full p d))
  (SourceDiagnosticState.SourceDiagnosticState.bind(SourceDiagnosticSyntax.SourceDiagnosticSyntax.inst1 body v 0)(SourceDiagnosticInference.selected full q d))).
 {apply bind_same;[apply reflexive|intro;apply selected]. }
 unfold SourceDiagnosticInference.letValue;destruct full;[|exact Tail].
 apply bind_same;[exact(infer p q Calls d ty)|intro tty].
 apply bind_same;[apply SourceDiagnosticViewBinders.sort;exact Calls|intro u].
 apply bind_same;[exact(infer p q Calls d v)|intro tv].
 apply bind_same;[exact(equal p q Calls d tv ty)|intros[]];[exact Tail|apply reflexive].
Qed.
Theorem io_lambda d ty body:Same(SourceDiagnosticInference.ioLambda p d ty body)(SourceDiagnosticInference.ioLambda q d ty body).
Proof.
 unfold SourceDiagnosticInference.ioLambda;apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer_io p q Calls(S d)ob)|intro;apply reflexive].
Qed.
Theorem io_pi d ty body:Same(SourceDiagnosticInference.ioPi p d ty body)(SourceDiagnosticInference.ioPi q d ty body).
Proof.
 unfold SourceDiagnosticInference.ioPi;apply bind_same;[exact(infer_io p q Calls d ty)|intro tty].
 apply bind_same;[apply SourceDiagnosticViewBinders.sort;exact Calls|intro u].
 apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer_io p q Calls(S d)ob)|intro bt].
 apply bind_same;[apply SourceDiagnosticViewBinders.sort;exact Calls|intro;apply reflexive].
Qed.
Theorem body full peel d e:Same(SourceDiagnosticInference.body full peel p a d e)(SourceDiagnosticInference.body full peel q b d e).
Proof.
 destruct e;cbn[SourceDiagnosticInference.body];try apply reflexive.
 - rewrite Read;destruct(SourceIndex.find b n)as[ci|];[|apply reflexive].
   destruct(Nat.eqb(length l)(length(cv_lparams(toConstantVal ci))));[apply SourceDiagnosticViewReads.types;exact Read|apply reflexive].
 - apply application.
 - destruct full;[apply SourceDiagnosticViewBinders.lambda;exact Calls|apply io_lambda].
 - destruct full;[apply SourceDiagnosticViewBinders.pi;exact Calls|apply io_pi].
 - apply let_value.
 - destruct l;[rewrite(proj1(CachedViewGuards.literals a b Read))|rewrite(proj2(CachedViewGuards.literals a b Read))];apply reflexive.
 - apply projection.
Qed.
Theorem full d e:Same(SourceDiagnosticInference.inferBodyI p a d e)(SourceDiagnosticInference.inferBodyI q b d e).
Proof. apply body. Qed.
Theorem io d e:Same(SourceDiagnosticInference.inferBodyIOI p a d e)(SourceDiagnosticInference.inferBodyIOI q b d e).
Proof. apply body. Qed.
End Calls.
End SourceDiagnosticViewInference.
Print Assumptions SourceDiagnosticViewInference.full.
Print Assumptions SourceDiagnosticViewInference.io.
