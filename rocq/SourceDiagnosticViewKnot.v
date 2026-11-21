(** Exact six-slot executable rich diagnostic knot equality at equal constant/table
    views. All callback equalities are discharged by induction on fuel. *)
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticExecutable
 SourceDiagnosticPointwise SourceDiagnosticViewCore SourceDiagnosticViewNormal SourceDiagnosticViewInference SourceDiagnosticViewEquality.
Unset Implicit Arguments.
Module SourceDiagnosticViewKnot.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem knot fuel:forall mode,Calls(SourceDiagnosticExecutable.knot mode a fuel)(SourceDiagnosticExecutable.knot mode b fuel).
Proof.
 induction fuel as[|fuel IH];intro mode.
 - constructor;intros;apply reflexive.
 - constructor;intros;cbn[SourceDiagnosticExecutable.knot SourceDiagnosticCore.whnfCore SourceDiagnosticCore.whnf SourceDiagnosticCore.infer
    SourceDiagnosticCore.defeq SourceDiagnosticCore.defeqE SourceDiagnosticCore.inferIO].
   + apply unary;intros;apply SourceDiagnosticViewCore.body;[apply IH|exact Read|exact Table].
   + apply unary;intros;apply SourceDiagnosticViewNormal.body;[apply IH|exact Read].
   + apply unary;intros;apply SourceDiagnosticViewInference.full;[apply IH|exact Read|exact Table].
   + apply SourceDiagnosticPointwise.boolean;intros;apply SourceDiagnosticViewEquality.body;[apply IH|exact Read|exact Table].
   + apply eager,SourceDiagnosticPointwise.boolean;intros;apply SourceDiagnosticViewEquality.body;[apply IH|exact Read|exact Table].
   + apply unary;intros;apply SourceDiagnosticViewInference.io;[apply IH|exact Read|exact Table].
Qed.
Theorem core mode:Calls(SourceDiagnosticExecutable.core mode a)(SourceDiagnosticExecutable.core mode b).
Proof. apply knot. Qed.
End Reads.
End SourceDiagnosticViewKnot.
Print Assumptions SourceDiagnosticViewKnot.knot.
Print Assumptions SourceDiagnosticViewKnot.core.
