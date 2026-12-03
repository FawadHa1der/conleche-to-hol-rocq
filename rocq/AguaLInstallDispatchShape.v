(** The complete literal dispatcher always returns the exact installation
    protocol when it succeeds; each selected branch returns before fallthrough. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInstallStepGoCode AguaLInstallResultShape.
Import ListNotations X64Words AguaL AguaLInstallStepGoCode AguaLInstallResultShape.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallDispatchShape.
Local Opaque exec invoke U W immediate deferred pinned.
Lemma guarded_shape p fuel condition selected rest s signal final:
 (forall result after,step p(exec p fuel)selected s=Ok(result,after)->ReturnedShape result)->
 (forall result after,step p(exec p fuel)rest s=Ok(result,after)->ReturnedShape result)->
 step p(exec p fuel)(Seq(Ite condition selected Skip)rest)s=Ok(signal,final)->ReturnedShape signal.
Proof.
 intros Selected Rest Run;cbn[step]in Run.
 destruct(evalC condition s)as[choice|error]eqn:Condition;cbn[bind]in Run;[|discriminate].
 destruct choice;cbn[step bind]in Run.
 - eapply sequence_return_shape;[exact Selected|exact Run].
 - exact(Rest signal final Run).
Qed.
Theorem execution p fuel pinName checkName valueName s signal final:
 step p(exec p fuel)(dispatch pinName checkName valueName)s=Ok(signal,final)->ReturnedShape signal.
Proof.
 unfold dispatch;intro Run.
 eapply guarded_shape;[intros;eapply pinned_shape;eassumption| |exact Run].
 intros result after Tail.
 eapply guarded_shape;[intros;eapply deferred_shape;eassumption| |exact Tail].
 intros result2 after2 Tail2.
 eapply guarded_shape;[intros;eapply pinned_shape;eassumption| |exact Tail2].
 intros result3 after3 Tail3;eapply immediate_shape;exact Tail3.
Qed.
End AguaLInstallDispatchShape.
Print Assumptions AguaLInstallDispatchShape.execution.
