(** The executed absolute-level guard controls every retained semantic
    field and return index of the complete nested constructor data. This
    concerns the actual readAt expressions; container kinds are unrestricted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenTyping FlatBlockAccess FlatTeleAcc U4Slots
  DeclaredValueLevels DatumDeclaredLevels NestedPosShape NestedPosDeriv NestedDataRows NestedRootData NestedAbsoluteData
  NestedConstructorOutputs NestedSemanticData SourceFrame SourceFramedReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedDeclaredSupport.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma fields_scoped:forall d fs,NestedPosShape.FieldsFrame d fs->ConstructorU4Slots.FieldsScoped d fs.
Proof.
  intros d fs;revert d;induction fs;intros d frames;[exact I|].
  split;[exact(SourceFramedReading.scope d a(proj1 frames))|exact(IHfs(S d)(proj2 frames))].
Qed.
Section Declared.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(holes:list Expr).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceFrame.Frame dep e->SourceFrame.Frame dep nf.
Theorem datum:forall d,NestedRootData.Checked ops env ctx holes d->SourceFrame.Frame(hiAt ctx 0)(NestedRootData.crest d)->
  NestedAbsoluteData.Checked ops env ctx d->
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.normalFields ctx(NestedSemanticData.datum d))/\
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.resultIndices ctx(NestedSemanticData.datum d)).
Proof.
  intros d[unique[crest[ty[sv[trees[infer[sort[deriv rest]]]]]]]]frame[vs[tail[sorts[levels checked]]]].
  pose proof(NestedPosShape.telescope ops env ctx normal _ _ deriv)as shape.
  cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
  destruct(shape frame)as[frames[result[kinds count]]].
  apply DatumDeclaredLevels.datum_defined.
  - exact(fields_scoped _ _ frames).
  - cbn[NestedSemanticData.datum FlatBlockAccessibility.datumResult FlatBlockAccessibility.datumNormals].
    rewrite count;exact(SourceFrame.wscoped_range _ _(proj1 result)).
  - exact count.
  - exact levels.
Qed.
Variables(ctors:list(list(ConstantVal*nat)))(data:list(list NestedRootData.Datum)).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env ctx holes))ctors data.
Hypothesis framed:forall m d,In d(nth m data[])->SourceFrame.Frame(hiAt ctx 0)(NestedRootData.crest d).
Hypothesis abs_run:checkAbsCtorSortsAll ops env ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Lemma selected:forall m d,In d(nth m data[])->
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.normalFields ctx(NestedSemanticData.datum d))/\
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.resultIndices ctx(NestedSemanticData.datum d)).
Proof.
  pose proof(NestedAbsoluteData.groups ops env ctx holes ctors data alignment abs_run)as all.
  intros m d inside;destruct(NestedDataRows.datum ops env ctx holes ctors data alignment m d inside)as[cs[j[cv[nf[atrow[atctor matched]]]]]].
  destruct(nth_error data m)as[row|]eqn:found.
  - rewrite(nth_error_nth _ _ []found)in inside.
    apply datum.
    + exact(proj2(proj2 matched)).
    + apply framed with(m:=m);rewrite(nth_error_nth _ _ []found);exact inside.
    + exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)all row(nth_error_In _ _ found))d inside).
  - apply nth_error_None in found;rewrite nth_overflow in inside by exact found;contradiction.
Qed.
Theorem support:forall ids pds,DeclaredValueLevels.FieldsDefined(ctxLps ctx)pds->
  (forall m,m<length(ctxNames ctx)->DeclaredValueLevels.FieldsDefined(ctxLps ctx)(ids m))->
  DeclaredValueLevels.Support(ctxLps ctx)ctx ids(NestedSemanticData.table data)pds.
Proof.
  intros ids pds parameters indices;constructor;[exact parameters|exact indices| |].
  - intros m bound fs inside;unfold FlatBlockAccessibility.fields,NestedSemanticData.table in inside;rewrite map_map in inside.
    apply in_map_iff in inside as[d[<- inside]];exact(proj1(selected m d inside)).
  - intros m bound j;unfold FlatBlockAccessibility.results,NestedSemanticData.table;rewrite map_map.
    destruct(nth_error(nth m data[])j)as[d|]eqn:found.
    + assert(mapped:nth_error(map(fun d=>FlatBlockAccessibility.resultIndices ctx(NestedSemanticData.datum d))(nth m data[]))j=
        Some(FlatBlockAccessibility.resultIndices ctx(NestedSemanticData.datum d)))by(rewrite nth_error_map,found;reflexivity).
      rewrite(nth_error_nth _ _ []mapped);exact(proj2(selected m d(nth_error_In _ _ found))).
    + apply nth_error_None in found;rewrite nth_overflow by(rewrite length_map;exact found);intros e inside;contradiction.
Qed.
End Declared.
End NestedDeclaredSupport.
Print Assumptions NestedDeclaredSupport.support.
