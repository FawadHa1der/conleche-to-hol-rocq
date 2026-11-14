(** Complete full and hereditary-IO cached inference-body congruence.
    Exact rejections and successor cache states agree at equal views. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedState CachedCoreCalls CachedInferenceBody
 CachedPointwise CachedViewReads CachedViewGuards CachedViewProjection CachedViewSpine CachedViewBinders.
Unset Implicit Arguments.
Module CachedViewInference.
Import BlockInstallation CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem selected full d e:Same(CachedInferenceBody.selected full p d e)(CachedInferenceBody.selected full q d e).
Proof. destruct full;[exact(infer p q Calls d e)|exact(infer_io p q Calls d e)]. Qed.
Theorem application full d e:Same(CachedInferenceBody.application full p d e)(CachedInferenceBody.application full q d e).
Proof.
 unfold CachedInferenceBody.application;apply bind_same;[apply selected|intro tf].
 apply CachedViewSpine.spine;exact Calls.
Qed.
Theorem projection full d sn i pe:Same(CachedInferenceBody.projection full p a d sn i pe)(CachedInferenceBody.projection full q b d sn i pe).
Proof.
 unfold CachedInferenceBody.projection;apply bind_same;[apply selected|intro te].
 apply bind_same;[exact(normal p q Calls d te)|intro w].
 rewrite(CachedViewProjection.inference a b Read Table);apply reflexive.
Qed.
Theorem let_value full d ty v body:Same(CachedInferenceBody.letValue full p d ty v body)(CachedInferenceBody.letValue full q d ty v body).
Proof.
 assert(Tail:Same(bindC(CachedPrimitiveSyntax.CachedPrimitiveSyntax.inst1M body v 0)(CachedInferenceBody.selected full p d))
  (bindC(CachedPrimitiveSyntax.CachedPrimitiveSyntax.inst1M body v 0)(CachedInferenceBody.selected full q d))).
 {apply bind_same;[apply reflexive|intro;apply selected]. }
 unfold CachedInferenceBody.letValue;destruct full;[|exact Tail].
 apply bind_same;[exact(infer p q Calls d ty)|intro tty].
 apply bind_same;[apply CachedViewBinders.sort;exact Calls|intro u].
 apply bind_same;[exact(infer p q Calls d v)|intro tv].
 apply bind_same;[exact(equal p q Calls d tv ty)|intros[]];[exact Tail|apply reflexive].
Qed.
Theorem io_lambda d ty body:Same(CachedInferenceBody.ioLambda p d ty body)(CachedInferenceBody.ioLambda q d ty body).
Proof.
 unfold CachedInferenceBody.ioLambda;apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer_io p q Calls(S d)ob)|intro;apply reflexive].
Qed.
Theorem io_pi d ty body:Same(CachedInferenceBody.ioPi p d ty body)(CachedInferenceBody.ioPi q d ty body).
Proof.
 unfold CachedInferenceBody.ioPi;apply bind_same;[exact(infer_io p q Calls d ty)|intro tty].
 apply bind_same;[apply CachedViewBinders.sort;exact Calls|intro u].
 apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer_io p q Calls(S d)ob)|intro bt].
 apply bind_same;[apply CachedViewBinders.sort;exact Calls|intro;apply reflexive].
Qed.
Theorem body full peel d e:Same(CachedInferenceBody.body full peel p a d e)(CachedInferenceBody.body full peel q b d e).
Proof.
 destruct e;cbn[CachedInferenceBody.body];try apply reflexive.
 - rewrite Read;destruct(SourceIndex.find b n)as[ci|];[|apply reflexive].
   destruct(Nat.eqb(length l)(length(cv_lparams(toConstantVal ci))));[apply CachedViewReads.types;exact Read|apply reflexive].
 - apply application.
 - destruct full;[apply CachedViewBinders.lambda;exact Calls|apply io_lambda].
 - destruct full;[apply CachedViewBinders.pi;exact Calls|apply io_pi].
 - apply let_value.
 - destruct l;[rewrite(proj1(CachedViewGuards.literals a b Read))|rewrite(proj2(CachedViewGuards.literals a b Read))];apply reflexive.
 - apply projection.
Qed.
Theorem full d e:Same(CachedInferenceBody.inferBodyI p a d e)(CachedInferenceBody.inferBodyI q b d e).
Proof. apply body. Qed.
Theorem io d e:Same(CachedInferenceBody.inferBodyIOI p a d e)(CachedInferenceBody.inferBodyIOI q b d e).
Proof. apply body. Qed.
End Calls.
End CachedViewInference.
Print Assumptions CachedViewInference.full.
Print Assumptions CachedViewInference.io.
