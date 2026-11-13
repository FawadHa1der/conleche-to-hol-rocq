(** The tag of an actual returned recursor class is its related node's
    stored index point. Replayed old positivity and the actual current
    matcher agree on this point even after the lookup context changes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  NestedPosDeriv BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck NestedContextReindex NestedPosReindex
  StoredLfpDatum StoredContainerCoverage StoredFormerSyntax StoredConstructorReading StoredLevelSyntax
  SourceRecursorWitness SourceReturnedClassRows SourceReturnedClassCoverage SourceTargetClasses
  SourceClassPoint SourceCallCandidateLanding SourceNodeAdmissible SourceNodeMatchReindex.
Unset Implicit Arguments.
Module SourceReturnedClassPoint.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck NestedPositivity.
Section Point.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(envI envC:Env)(model:EnvModel envC)(ctx:NestCtx)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H(em_cval model)).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval model)presentations).
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Hypothesis cover:StoredContainerCoverage.Cover envC next blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds envC(em_cval model)datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum envC.
Hypothesis levelSyntax:forall datum,In datum blocks->StoredLevelSyntax.Holds datum.
Hypothesis inds:forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(Env_find envC n).
Hypothesis containers:forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer next n.
Hypothesis groups:forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall np,
  groupCtors ctx np(n::nestFrameMates ctx n)=groupCtors next np(n::nestFrameMates ctx n).
Theorem checked:forall ops p params ctors rd initial nested table cvs block out g prefix gens,
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops envC p nested params table rd initial cvs block out g prefix gens->
  forall ns c b,c<length out->SourceReturnedClassCoverage.Related ops envI envC p(map cv_type cvs)ctx out ns c b->
  forall phi is,SourceClassPoint.point C M own blocks envC p out phi c is=
    SourceNodeAdmissible.point C M envC own blocks ns phi b
      (SourceCallCandidateLanding.component C M H envC model own presentations ns p out c b)is.
Proof.
  intros ops p params ctors rd initial nested table cvs block out g prefix gens classes facts ns c b bound related phi is.
  destruct related as[[zero[m selected]]|[positive[bounded[run matched]]]].
  - subst b.
    destruct(SourceReturnedClassRows.checked ops envI envC p params ctors rd initial nested table cvs block out g prefix gens classes facts c bound)
      as[target[targetBound[reading[majorAt[inClass targetMember]]]]].
    rewrite selected in targetMember;cbn[SourceCallCandidateLanding.component].
    rewrite targetMember;apply SourceClassPoint.own;assumption.
  - rewrite(SourceCallCandidateLanding.component_positive C M H envC model own presentations ns p out c b positive).
    destruct(SourceNodeMatchReindex.replay ctx(Env_find envC)inds containers groups ops envI envC ops p(map cv_type cvs)
      (SourceTargetClasses.major out c)(SourceNodeOwners.SourceNodeOwners.entry ns b)run matched)as[replayed matching].
    exact(SourceClassPoint.matched C M H envC next(em_cval model)own presentations cover syntax readings levelSyntax
      (NestedPosReindex.pinned ops envI)ops p(map cv_type cvs)out c ns b phi positive replayed matching is).
Qed.
End Point.
End SourceReturnedClassPoint.
Print Assumptions SourceReturnedClassPoint.checked.
