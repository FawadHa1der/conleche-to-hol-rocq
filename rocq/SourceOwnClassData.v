(** The own-class branch uses node zero's actual parameter frame and
    member coordinate. Only the genuine source index guard is needed;
    carrier, injection and fitted constructors share their definitions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockPositivity BlockRecursor
  StoredLfpDatum StoredClassFamily StoredGroupCoordinates SourceTargetClasses SourceCanonicalClasses
  NestedPosDeriv SourcePosTree SourceNodeList SourceNodeAdmissible SourceRootValuation.
Unset Implicit Arguments.
Module SourceOwnClassData.
Import BlockPositivity BlockRecursors.
Section Own.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))(cval:Name->(Name->nat)->V)
  (env:Env)(ctx:NestCtx)(ns:list NestedPositivity.PosTree)(p:InductiveBlocks.BlockShape)
  (out:list SourceTargetClasses.Row)(phi:Name->nat)(base:nat->V)(xs:list V).
Theorem checked:forall c m,
  majorMember(SourceTargetClasses.major out c)=Some m->InductiveBlocks.recTgtAt p c=m->
  majorInd(SourceTargetClasses.major out c)=StoredLfpDatum.member own m->
  NoDup(StoredLfpDatum.names own)->length(StoredLfpDatum.names own)=StoredLfpDatum.members own->
  m<StoredLfpDatum.members own->ctxNumParams ctx=InductiveBlocks.bs_nP p->
  SourceCanonicalClasses.guard C M H own cval env p out phi base xs c->
  let frame:=SourceNodeAdmissible.frame C M H cval env ctx ns phi base xs 0 in
  SourceNodeAdmissible.component env own blocks ns 0(majorInd(SourceTargetClasses.major out c))=m /\
  SourceCanonicalClasses.indices C M H own blocks cval env p out phi base xs c=
    StoredLfpDatum.indices C M H own phi frame m /\
  SourceCanonicalClasses.carrier C M H own blocks cval env p out phi base xs c=
    StoredLfpDatum.carrier C M H own phi frame m /\
  (forall j fs,SourceCanonicalClasses.injection own blocks env p out phi c j fs=StoredLfpDatum.injection own phi m j fs) /\
  (forall t j fs,SourceCanonicalClasses.fitted C M H own blocks cval env p out phi base xs c t j fs<->
    StoredLfpDatum.Fits C M H own phi frame(StoredLfpDatum.carrier C M H own phi frame)t m j fs).
Proof.
  intros c m ownMajor target named unique nameCount bound params guard frame.
  assert(family:SourceCanonicalClasses.datum own blocks env out c=own).
  { unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum;rewrite ownMajor;reflexivity. }
  assert(levels:SourceCanonicalClasses.levels env out phi c=phi).
  { unfold SourceCanonicalClasses.levels,SourceTargetClasses.levels;rewrite ownMajor;reflexivity. }
  assert(member:SourceCanonicalClasses.member own blocks env p out c=m).
  { unfold SourceCanonicalClasses.member,SourceTargetClasses.member;rewrite ownMajor;exact target. }
  assert(sameFrame:SourceTargetClasses.frame C M H cval env p out phi base xs c=frame).
  { unfold SourceTargetClasses.frame,frame,SourceNodeAdmissible.frame,SourceRootValuation.parameters;rewrite ownMajor,params;reflexivity. }
  split.
  - unfold SourceNodeAdmissible.component,SourceNodeAdmissible.datum,SourceNodeList.datum;rewrite named.
    unfold StoredGroupCoordinates.index,StoredLfpDatum.member.
    rewrite(StoredGroupCoordinates.find_nth _ unique m ltac:(rewrite nameCount;exact bound));reflexivity.
  - unfold ST in *;split.
    + unfold SourceCanonicalClasses.indices,SourceTargetClasses.indices.
      rewrite(StoredClassFamily.guarded C M H _ _ _ _ _ c guard).
      change(StoredLfpDatum.indices C M H(SourceCanonicalClasses.datum own blocks env out c)
        (SourceCanonicalClasses.levels env out phi c)(SourceTargetClasses.frame C M H cval env p out phi base xs c)
        (SourceCanonicalClasses.member own blocks env p out c)=StoredLfpDatum.indices C M H own phi frame m).
      rewrite family,levels,sameFrame,member;reflexivity.
    + split.
      * unfold SourceCanonicalClasses.carrier,SourceTargetClasses.carrier,StoredClassFamily.carrier.
        change(StoredLfpDatum.carrier C M H(SourceCanonicalClasses.datum own blocks env out c)
          (SourceCanonicalClasses.levels env out phi c)(SourceTargetClasses.frame C M H cval env p out phi base xs c)
          (SourceCanonicalClasses.member own blocks env p out c)=StoredLfpDatum.carrier C M H own phi frame m).
        rewrite family,levels,sameFrame,member;reflexivity.
      * split.
        -- intros j fs;unfold SourceCanonicalClasses.injection,SourceTargetClasses.injection,StoredClassFamily.injection.
           change(StoredLfpDatum.injection(SourceCanonicalClasses.datum own blocks env out c)
             (SourceCanonicalClasses.levels env out phi c)(SourceCanonicalClasses.member own blocks env p out c)j fs=
             StoredLfpDatum.injection own phi m j fs).
           rewrite family,levels,member;reflexivity.
        -- intros t j fs;unfold SourceCanonicalClasses.fitted,SourceTargetClasses.fitted,StoredClassFamily.fitted,StoredClassFamily.fits.
           change(StoredLfpDatum.Fits C M H(SourceCanonicalClasses.datum own blocks env out c)
             (SourceCanonicalClasses.levels env out phi c)(SourceTargetClasses.frame C M H cval env p out phi base xs c)
             (StoredLfpDatum.carrier C M H(SourceCanonicalClasses.datum own blocks env out c)
               (SourceCanonicalClasses.levels env out phi c)(SourceTargetClasses.frame C M H cval env p out phi base xs c))
             t(SourceCanonicalClasses.member own blocks env p out c)j fs<->
             StoredLfpDatum.Fits C M H own phi frame(StoredLfpDatum.carrier C M H own phi frame)t m j fs).
           rewrite family,levels,sameFrame,member;reflexivity.

Qed.
End Own.
End SourceOwnClassData.
Print Assumptions SourceOwnClassData.checked.
