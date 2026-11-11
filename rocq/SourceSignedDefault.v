(** Actual default-prelude memoized byte acceptance constructs the
    enriched stored foundation. Arbitrary inputs retain the explicit
    flat/own eligibility of the currently proved semantic fold. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  Frontend ExportC BlockInstall HoleAcc CoreKnot NatWfChecks SourceCheckDecl SourcePreparation
  SourceFlatCached SourceSignedFoundation SourceSignedCached CachedConcreteFrontend
  SourcePreludeBytes SourcePreludeParse SourcePreludeFrontend.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedDefault.
Import BlockInstallation SourcePreludeFrontend.
Local Opaque ExportC.parseChunks SourcePreludeBytes.chunks SourcePreludeParse.declarations.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted:forall chunks out,
  (forall st,ExportC.parseChunks chunks=inr st->
    SourceFlatCached.Eligible mode pins(SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st)))->
  run mode pins chunks=inr out->exists st fuel(model:EnvModel out),
    ExportC.parseChunks chunks=inr st /\
    SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins
      (SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))=ret out /\
    inhabited(SourceSignedFoundation.State C M H out model).
Proof.
  intros chunks out scope success;unfold run in success;rewrite builtin_parsed in success.
  destruct(CachedConcreteFrontend.run mode pins SourcePreludeParse.declarations chunks)as[error|next]eqn:check;
    [discriminate|inversion success;subst next].
  exact(SourceSignedCached.bytes C M H mode pins verified OccChoice TupleExt TreeMeta
    SourcePreludeParse.declarations chunks out scope check).
Qed.
End Foundation.
End SourceSignedDefault.
Print Assumptions SourceSignedDefault.accepted.
