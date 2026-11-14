(** The exact shared push history used by all-record worker/serial runs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceIndexTwin SourceDeltaAlgebra.
Import ListNotations SourceIndexDelta.
Unset Implicit Arguments.
Module SourcePushedFrom.
Definition Pushed(a b x y:SourceIndex.Indexed):=exists L Q,x=pushDelta L Q a/\y=pushDelta L Q b.
Theorem reflexive a b:Pushed a b a b.
Proof. exists[],[];split;reflexivity. Qed.
Theorem push a b ci:Pushed a b(SourceIndex.push a ci)(SourceIndex.push b ci).
Proof. exists[ci],[];split;reflexivity. Qed.
Theorem all a b L:Pushed a b(pushAll L a)(pushAll L b).
Proof. exists L,[];split;reflexivity. Qed.
Theorem table a b t:Pushed a b(SourceIndex.pushTable a t)(SourceIndex.pushTable b t).
Proof. exists[],[t];split;reflexivity. Qed.
Theorem transitive a b x y u v:Pushed a b x y->Pushed x y u v->Pushed a b u v.
Proof.
 intros[L[Q[-> ->]]][L'[Q'[-> ->]]];exists(L++L'),(Q++Q');split;apply SourceDeltaAlgebra.delta_append.
Qed.
Theorem twin a b x y:SourceIndexTwin.Twin a b->Pushed a b x y->SourceIndexTwin.Twin x y.
Proof. intros Twin[L[Q[-> ->]]];apply SourceIndexTwin.delta;exact Twin. Qed.
End SourcePushedFrom.
Print Assumptions SourcePushedFrom.transitive.
Print Assumptions SourcePushedFrom.twin.
