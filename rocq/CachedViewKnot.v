(** Exact six-slot executable cached knot equality at equal constant/table
    views. All callback equalities are discharged by induction on fuel. *)
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedExecutable
 CachedPointwise CachedViewCore CachedViewNormal CachedViewInference CachedViewEquality.
Unset Implicit Arguments.
Module CachedViewKnot.
Import CachedState CachedPointwise.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem knot fuel:forall mode,Calls(CachedExecutable.knot mode a fuel)(CachedExecutable.knot mode b fuel).
Proof.
 induction fuel as[|fuel IH];intro mode.
 - constructor;intros;apply reflexive.
 - constructor;intros;cbn[CachedExecutable.knot CachedCoreCalls.whnfCore CachedCoreCalls.whnf CachedCoreCalls.infer
    CachedCoreCalls.defeq CachedCoreCalls.defeqE CachedCoreCalls.inferIO].
   + apply unary;intros;apply CachedViewCore.body;[apply IH|exact Read|exact Table].
   + apply unary;intros;apply CachedViewNormal.body;[apply IH|exact Read].
   + apply unary;intros;apply CachedViewInference.full;[apply IH|exact Read|exact Table].
   + apply CachedPointwise.boolean;intros;apply CachedViewEquality.body;[apply IH|exact Read|exact Table].
   + apply eager,CachedPointwise.boolean;intros;apply CachedViewEquality.body;[apply IH|exact Read|exact Table].
   + apply unary;intros;apply CachedViewInference.io;[apply IH|exact Read|exact Table].
Qed.
Theorem core mode:Calls(CachedExecutable.core mode a)(CachedExecutable.core mode b).
Proof. apply knot. Qed.
End Reads.
End CachedViewKnot.
Print Assumptions CachedViewKnot.knot.
Print Assumptions CachedViewKnot.core.
