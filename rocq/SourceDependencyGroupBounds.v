(** Every group built from records below n has a dependency key below n.
    This derives bucket safety from recDeps and the actual grouping loop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsSet SourceInstallDependencyCounts SourceDependencyGroups
 SourceDependencyGroupFold SourceDependencyGroupedChunk.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGroupBounds.
Module G:=SourceDependencyGroups.
Module D:=SourceInstallDependencyCounts.
Module F:=SourceDependencyGroupFold.
Module C:=SourceDependencyGroupedChunk.
Definition Keys n s:=Forall(fun group:G.Group=>fst group<n)(G.groups s).
Lemma replace A(P:A->Prop)xs i value:Forall P xs->P value->Forall P(ExportRoundsSet.set A xs i value).
Proof. intros All Valid;revert i;induction All;intros[|i];cbn[ExportRoundsSet.set];constructor;auto. Qed.
Lemma change n gs i k:Forall(fun group:G.Group=>fst group<n)gs->Forall(fun group:G.Group=>fst group<n)(G.change gs i k).
Proof.
 intro All;unfold G.change;destruct(nth_error gs i)as[[d members]|]eqn:At;[|exact All].
 apply replace;[exact All|].
 rewrite Forall_forall in All;exact(All(d,members)(nth_error_In gs i At)).
Qed.
Theorem step n s d k:Keys n s->d<n->Keys n(G.add s d k).
Proof.
 intros All Inside;unfold G.add;destruct(G.index s d);unfold Keys;cbn[G.groups].
 - apply change;exact All.
 - apply Forall_app;split;[exact All|constructor;[exact Inside|constructor]].
Qed.
Theorem inner n deps k:Forall(fun d=>d<n)deps->forall s,Keys n s->Keys n(F.run deps k s).
Proof.
 intro All;induction All;intros s Ready;[exact Ready|cbn[F.run fold_left];apply IHAll;apply step;assumption].
Qed.
Theorem records hash base gate ds n keys:Forall(fun k=>k<n)keys->forall s,Keys n s->
 Keys n(C.records hash base gate ds keys s).
Proof.
 intro All;induction All as[|k keys KBound All IH];intros s Ready;[exact Ready|cbn[C.records fold_left];apply IH;apply inner;[|exact Ready]].
 pose proof(D.earlier hash base gate ds k)as Earlier;eapply Forall_impl;[|exact Earlier];intros dep Before;exact(Nat.lt_trans dep k n Before KBound).
Qed.
Theorem chunk hash base gate ds n lo hi:hi<=n->Keys n(C.run hash base gate ds lo hi).
Proof.
 intro Bound;apply records;[|constructor].
 rewrite Forall_forall;intros k Member;apply in_seq in Member;lia.
Qed.
End SourceDependencyGroupBounds.
Print Assumptions SourceDependencyGroupBounds.chunk.
