(** Original Fast input, pinned prelude, computed prediction/worker slots,
    terminating phase-B scheduling with separate publication operations, and the constructed foundation.
    Native IO/runtime/compiler linkage remains an explicit open boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 SourceInterleavedFrontend SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteInterleaved.
Local Opaque SourceInterleavedFrontend.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model_exists input missing hash parts jobs out:0<parts->
 SourceInterleavedFrontend.run mode pins input missing hash parts jobs=inr out->inhabited(Model out).
Proof.
 intros Parts Accepted;pose proof(SourceInterleavedFrontend.chunks mode pins input missing hash parts jobs out Parts Accepted)as Checked.
 exact(SourceCompleteFast.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
Theorem no_false_constant input missing hash parts jobs out ci:0<parts->
 SourceInterleavedFrontend.run mode pins input missing hash parts jobs=inr out->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros Parts Accepted;pose proof(SourceInterleavedFrontend.chunks mode pins input missing hash parts jobs out Parts Accepted)as Checked.
 apply(SourceCompleteFast.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta input out ci Checked).
Qed.
Theorem checker input missing hash parts jobs out:0<parts->
 SourceInterleavedFrontend.run mode pins input missing hash parts jobs=inr out->exists model:EnvModel out,
 forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intros Parts Accepted;pose proof(SourceInterleavedFrontend.chunks mode pins input missing hash parts jobs out Parts Accepted)as Checked.
 exact(SourceCompleteFast.checker C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
End Foundation.
End SourceCompleteInterleaved.
Print Assumptions SourceCompleteInterleaved.model_exists.
Print Assumptions SourceCompleteInterleaved.no_false_constant.
Print Assumptions SourceCompleteInterleaved.checker.
