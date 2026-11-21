(** All constructor/header/field-sort and block-index checks preserve
    exact cached executions under equal reads and block operations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticBlockOps BlockInstall SourceIndex SourceDiagnosticBlockConstructors CachedWfPins
 SourceDiagnosticPointwise SourceDiagnosticViewBlockOps SourceDiagnosticViewFormerChecks CachedViewGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewConstructorChecks.
Import BlockInstallation SourceDiagnosticBlockConstructors SourceDiagnosticPointwise.
Section Ops.
Variables(p q:SourceDiagnosticBlockOps.Ops)(a b:SourceIndex.Indexed).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem sorts isProp large sort np fvs args n:
 Same(checkStructFieldSortsI p a isProp large sort np fvs args n)(checkStructFieldSortsI q b isProp large sort np fvs args n).
Proof.
 induction n;[apply reflexive|].
 cbn[checkStructFieldSortsI];apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.infer p q Ops)|intro].
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.sort p q Ops)|intro].
 apply bind_same;[apply reflexive|intro];apply bind_same;[exact IHn|intro;apply reflexive].
Qed.
Theorem one a0 b0 t lps np ni sort isProp large cv nf cvTa:
 (forall n,SourceIndex.find a0 n=SourceIndex.find b0 n)->
 Same(checkSumCtor p a0 a t lps np ni sort isProp large cv nf cvTa)
 (checkSumCtor q b0 b t lps np ni sort isProp large cv nf cvTa).
Proof.
 intro Read0;unfold checkSumCtor.
 apply bind_same;[apply SourceDiagnosticViewFormerChecks.constant;assumption|intro].
 do 4(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply SourceDiagnosticViewFormerChecks.domains;exact Ops|intro].
 do 2(apply bind_same;[apply reflexive|intro]).
 assert(All:forall xs,forallb(CachedGuards.CachedGuards.constsResolveFP a0)xs=
 forallb(CachedGuards.CachedGuards.constsResolveFP b0)xs).
 { intro xs;apply CachedWfPins.all_equal;apply CachedViewGuards.resolution;exact Read0. }
 assert(Fields:forall xs,forallb(fun x=>CachedGuards.CachedGuards.constsResolveFP a0(fvarTypeD x))xs=
 forallb(fun x=>CachedGuards.CachedGuards.constsResolveFP b0(fvarTypeD x))xs).
 { intro xs;apply CachedWfPins.all_equal;intro x;apply CachedViewGuards.resolution;exact Read0. }
 rewrite Fields,All;do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply sorts|intro;apply reflexive].
Qed.
Theorem sum a0 b0 t lps np ni sort isProp large cvTa cs:
 (forall n,SourceIndex.find a0 n=SourceIndex.find b0 n)->
 Same(checkSumCtors p a0 a t lps np ni sort isProp large cvTa cs)
 (checkSumCtors q b0 b t lps np ni sort isProp large cvTa cs).
Proof.
 intro Read0;induction cs as[|[cv nf]rest IH];[apply reflexive|].
 cbn[checkSumCtors];apply bind_same;[apply one;exact Read0|intro].
 apply bind_same;[exact IH|intro;apply reflexive].
Qed.
Theorem block a0 b0 shape members:(forall n,SourceIndex.find a0 n=SourceIndex.find b0 n)->
 Same(checkBlockCtors p a0 a shape members)(checkBlockCtors q b0 b shape members).
Proof.
 intro Read0;induction members as[|[ms cvTa]rest IH];[apply reflexive|].
 cbn[checkBlockCtors];apply bind_same;[apply sum;exact Read0|intro].
 apply bind_same;[exact IH|intro;apply reflexive].
Qed.
Theorem indices shape members:Same(checkBlockIdxSorts p a shape members)(checkBlockIdxSorts q b shape members).
Proof.
 induction members as[|[ms cvTa]rest IH];[apply reflexive|].
 cbn[checkBlockIdxSorts];apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply sorts|intro];apply bind_same;[exact IH|intro;apply reflexive].
Qed.
End Ops.
End SourceDiagnosticViewConstructorChecks.
Print Assumptions SourceDiagnosticViewConstructorChecks.block.
Print Assumptions SourceDiagnosticViewConstructorChecks.indices.
