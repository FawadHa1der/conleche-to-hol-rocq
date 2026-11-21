(** Exact complete whole-spine head reduction at equal worker/serial views. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore CachedReductionSyntax SourceDiagnosticHeadReduction
 SourceDiagnosticPointwise SourceDiagnosticViewIota.
Unset Implicit Arguments.
Module SourceDiagnosticViewSpinal.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Lemma arity e:CachedReductionSyntax.iotaArityOk a e=CachedReductionSyntax.iotaArityOk b e.
Proof. unfold CachedReductionSyntax.iotaArityOk;destruct(getAppFn e);try reflexivity;rewrite Read;reflexivity. Qed.
Theorem guarded mode d e:Same(SourceDiagnosticHeadReduction.guardedIotaI mode p a d e)(SourceDiagnosticHeadReduction.guardedIotaI mode q b d e).
Proof.
 unfold SourceDiagnosticHeadReduction.guardedIotaI;rewrite arity;destruct(CachedReductionSyntax.iotaArityOk b e);
 [apply SourceDiagnosticViewIota.recursor;assumption|apply reflexive].
Qed.
Theorem advance mode d v arg rest next next':(forall e,Same(next e)(next' e))->
 Same(SourceDiagnosticHeadReduction.advanceI mode p a d v arg rest next)(SourceDiagnosticHeadReduction.advanceI mode q b d v arg rest next').
Proof.
 intro Next;unfold SourceDiagnosticHeadReduction.advanceI;apply bind_same;[apply guarded|intros[e|]];
 [apply reflexive|apply Next].
Qed.
Theorem spine args:forall mode d v,Same(SourceDiagnosticHeadReduction.whnfAppI mode p a d v args)(SourceDiagnosticHeadReduction.whnfAppI mode q b d v args).
Proof.
 induction args as[|arg rest IH];intros mode d v;[apply reflexive|].
 destruct v;cbn[SourceDiagnosticHeadReduction.whnfAppI];try apply reflexive;apply advance;intro;apply IH.
Qed.
End Reads.
End SourceDiagnosticViewSpinal.
Print Assumptions SourceDiagnosticViewSpinal.spine.
