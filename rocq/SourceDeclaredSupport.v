(** Declared universe support for retained constructor data follows from
    the executed level guards and actual source frame preservation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono FlatTeleAcc FlatBlockAccess
  CtorDataExtraction FieldWalkFacts DeclaredValueLevels DatumDeclaredLevels RecordedConstructorChecks AbsoluteFieldChecks
  SourceFrame SourceFieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeclaredSupport.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Data.
Variables(env:Env)(ops:CheckerOps)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FlatBlockAccessibility.CtorDatum)).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))ctors outs dss.
Hypothesis normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf.
Hypothesis framed:forall m d,In d(nth m dss[])->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis abs_run:checkAbsCtorSortsAll ops env ctx ctors outs=ret tt.
Theorem matched:forall ca out d,ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->
  SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->allLevelParamsDefined(ctxLps ctx)(snd out)=true->
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.normalFields ctx d) /\
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros ca out d[[hd rest][hn[ho hm]]]hs hl;rewrite ho in hl;cbn[snd]in hl.
  destruct(SourceFieldInvariants.fields_scoped ops env normal_frame ctx [] _ _ _ _ _ _ _ hd hs)as[ha[hfs hrest]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hd)as[h1[h2 h3]].
  apply DatumDeclaredLevels.datum_defined;[exact hfs|rewrite h3;exact(proj1 hrest)|exact h3|exact hl].
Qed.
Theorem datum:forall m d,In d(nth m dss[])->
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.normalFields ctx d) /\
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros m d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  eapply matched with(ca:=(cv,nf))(out:=out);[exact hdata|exact(framed m d hd)|].
  exact(DatumDeclaredLevels.checked_levels _ _ _ _ _(AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)j(cv,nf)out hj hout).
Qed.
Theorem support:forall ids pds,
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)pds->
  (forall m,m<length(ctxNames ctx)->DeclaredValueLevels.FieldsDefined(ctxLps ctx)(ids m))->
  DeclaredValueLevels.Support(ctxLps ctx)ctx ids(fun m=>nth m dss[])pds.
Proof.
  intros ids pds hp hi;constructor;[exact hp|exact hi| |].
  - intros m hm fs hf;unfold FlatBlockAccessibility.fields in hf;apply in_map_iff in hf as[d[<- hd]];exact(proj1(datum m d hd)).
  - intros m hm j;unfold FlatBlockAccessibility.results;destruct(nth_error(nth m dss[])j)as[d|]eqn:hd.
    + assert(hj:j<length(nth m dss[]))by(apply nth_error_Some;rewrite hd;discriminate).
      assert(hmap:nth_error(map(FlatBlockAccessibility.resultIndices ctx)(nth m dss[]))j=Some(FlatBlockAccessibility.resultIndices ctx d))
        by(rewrite nth_error_map,hd;reflexivity).
      rewrite(nth_error_nth _ _ []hmap).
      exact(proj2(datum m d(nth_error_In _ _ hd))).
    + apply nth_error_None in hd;rewrite nth_overflow by(rewrite length_map;exact hd);intros e he;contradiction.
Qed.
End Data.
End SourceDeclaredSupport.
Print Assumptions SourceDeclaredSupport.support.
