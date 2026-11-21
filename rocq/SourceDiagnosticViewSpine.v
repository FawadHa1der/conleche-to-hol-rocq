(** Both inference grades preserve exact application diagnostics and
    cached states when recursive calls agree pointwise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CoreInference SourceDiagnosticCore SourceDiagnosticSpine SourceDiagnosticPointwise.
Import ListNotations SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewSpine.
Module D:=SourceDiagnosticSpine.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem argument_eq d a ta ty:Same(D.defeqArg p d a ta ty)(D.defeqArg q d a ta ty).
Proof. unfold D.defeqArg;destruct(CoreInference.isEagerReduce a);[apply(equal_eager p q Calls)|apply(equal p q Calls)]. Qed.
Theorem argument full d a ty:Same(D.checkArg full p d a ty)(D.checkArg full q d a ty).
Proof.
 unfold D.checkArg;destruct full;[|apply reflexive].
 apply bind_same;[exact(infer p q Calls d a)|intro ta].
 apply bind_same;[apply argument_eq|intro;apply reflexive].
Qed.
Theorem spine args:forall full d ty acc,Same(D.inferSpine full p d ty acc args)(D.inferSpine full q d ty acc args).
Proof.
 induction args as[|arg rest IH];intros full d ty acc;[apply reflexive|].
 destruct ty;cbn[D.inferSpine].
 all:apply bind_same;[apply reflexive|intro opened].
 all:try(apply bind_same;[apply argument|intro;apply IH]).
 all:apply bind_same;[apply(normal p q Calls)|intro w;destruct w;try apply reflexive].
 all:apply bind_same;[apply argument|intro;apply IH].
Qed.
End Calls.
End SourceDiagnosticViewSpine.
Print Assumptions SourceDiagnosticViewSpine.spine.
