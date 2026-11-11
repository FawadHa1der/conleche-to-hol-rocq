(** Byte-level rejection for the actual memoized frontend with its pinned
    prelude. The executed general blocks retain the explicit flat/own
    eligibility of the constructed foundation; no model is an input. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  Frontend ExportC BlockInstall HoleAcc NatWfChecks SourcePreparation SourceFlatCached
  SourcePreludeParse SourcePreludeFrontend SourceDefaultFrontend.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDefaultFalse.
Import BlockInstallation.
Local Opaque ExportC.parseChunks SourcePreludeParse.declarations SourcePreludeFrontend.run.
Section Rejection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem rejected:forall chunks,
  (forall st,ExportC.parseChunks chunks=inr st->
    SourceFlatCached.Eligible mode pins(SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st)))->
  ExportC.ChunksHaveFalseRecords chunks->
  exists error,SourcePreludeFrontend.run mode pins chunks=inl error.
Proof.
  intros chunks scope records.
  destruct(SourcePreludeFrontend.run mode pins chunks)as[error|out]eqn:run;
    [exists error;reflexivity|].
  destruct(SourceDefaultFrontend.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
    chunks out scope run)as[st[fuel[model[parsed[checked[foundation nofalse]]]]]].
  destruct(@ExportC.parseChunks_hasFalse chunks st records parsed)as[name[value member]].
  exfalso;apply(nofalse(mkConstantVal name[](EConst falseName[]))value eq_refl).
  exact(SourcePreparation.keeps SourcePreludeParse.declarations(st_decls st)_ member).
Qed.
End Rejection.
End SourceDefaultFalse.
Print Assumptions SourceDefaultFalse.rejected.
