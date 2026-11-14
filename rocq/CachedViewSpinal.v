(** Exact complete whole-spine head reduction at equal worker/serial views. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedReductionSyntax CachedSpinalReduction
 CachedPointwise CachedViewIota.
Unset Implicit Arguments.
Module CachedViewSpinal.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Lemma arity e:CachedReductionSyntax.iotaArityOk a e=CachedReductionSyntax.iotaArityOk b e.
Proof. unfold CachedReductionSyntax.iotaArityOk;destruct(getAppFn e);try reflexivity;rewrite Read;reflexivity. Qed.
Theorem guarded mode d e:Same(CachedSpinalReduction.guardedIotaI mode p a d e)(CachedSpinalReduction.guardedIotaI mode q b d e).
Proof.
 unfold CachedSpinalReduction.guardedIotaI;rewrite arity;destruct(CachedReductionSyntax.iotaArityOk b e);
 [apply CachedViewIota.recursor;assumption|apply reflexive].
Qed.
Theorem advance mode d v arg rest next next':(forall e,Same(next e)(next' e))->
 Same(CachedSpinalReduction.advanceI mode p a d v arg rest next)(CachedSpinalReduction.advanceI mode q b d v arg rest next').
Proof.
 intro Next;unfold CachedSpinalReduction.advanceI;apply bind_same;[apply guarded|intros[e|]];
 [apply reflexive|apply Next].
Qed.
Theorem spine args:forall mode d v,Same(CachedSpinalReduction.whnfAppI mode p a d v args)(CachedSpinalReduction.whnfAppI mode q b d v args).
Proof.
 induction args as[|arg rest IH];intros mode d v;[apply reflexive|].
 destruct v;cbn[CachedSpinalReduction.whnfAppI];try apply reflexive;apply advance;intro;apply IH.
Qed.
End Reads.
End CachedViewSpinal.
Print Assumptions CachedViewSpinal.spine.
