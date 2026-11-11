(** An executed nested frame supplies its full positivity derivation and
    recorded constructor provenance. Stored constructor scopes discharge
    the crest-frame requirements, including frames above the root block. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceScopes
  CachedStoredFrames NestCrestFrames NestStoredConstructors NestContainerFrames NestContainerGeometry
  NestedPosDeriv NestedPosFacts NestedPosRecords NestedFieldDerivation NestedConstructorDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrameDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Lemma progress_member:forall ctx prog,ProgScoped ctx prog->forall h,In h prog->
  forall x,In x(keyArgs(holeKey h))->SourceFrame.WScoped(hiAt ctx(length prog))x.
Proof.
  intros ctx prog scoped h member x hx.
  apply in_rev in member;apply In_nth_error in member as[i hi];exact(scoped i h hi x hx).
Qed.
Lemma progress_grow:forall ctx prog us ds grp,ProgScoped ctx prog->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->
  ProgScoped ctx(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Proof.
  intros ctx prog us ds grp scoped framed i h entry x hx.
  pose proof(nth_error_In _ _ entry)as member;apply in_rev in member;apply in_app_iff in member as[new|old].
  - apply in_rev in new;unfold grpNews in new;apply in_map_iff in new as[p[<- hp]].
    cbn[holeKey keyArgs]in hx.
    apply(SourceFrame.wscoped_mono x(hiAt ctx(length prog)));[|exact(proj1(proj1(Forall_forall _ _)framed x hx))].
    unfold hiAt;rewrite length_app,length_rev;lia.
  - apply(SourceFrame.wscoped_mono x(hiAt ctx(length prog)));[|exact(progress_member ctx prog scoped h old x hx)].
    unfold hiAt;rewrite length_app,length_rev;lia.
Qed.
Lemma progress_height:forall ctx prog us ds grp,
  hiAt ctx(length(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog))=
  hiAt ctx(length prog)+length grp.
Proof. intros;unfold hiAt,grpNews;rewrite length_app,length_rev,length_map;lia. Qed.
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(rec:Walk).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis derived:NestedFieldDerivation.RunDeriv ops env ctx rec.
Theorem crests:forall hi us ds grp cs,
  nestGroupCtors ctx(length ds)(map fst grp)=ret cs->
  Forall(SourceFrame.Frame hi)ds->Forall(fun p=>SourceFrame.Frame hi(snd p))grp->
  NestedConstructorDerivation.CrestFrames(hi+length grp)us ds(map fst grp)(grpHoles hi grp)cs.
Proof.
  intros hi us ds grp cs group params members cv nf belongs crest run.
  pose proof(NestStoredConstructors.group env ctx scopes lookup _ _ _ group)as closed.
  destruct(proj1(Forall_forall _ _)closed(cv,nf)belongs)as[hf hb];cbn[fst]in hf,hb.
  apply(NestCrestFrames.crest(map fst grp)us ds(grpHoles hi grp)
    (instantiateLevels(cv_lparams cv)us(cv_type cv))crest(hi+length grp));[| | | |exact run].
  - apply NestContainerGeometry.mapped_length.
  - pose proof(CachedStoredFrames.closed_levels 0(cv_lparams cv)us(cv_type cv)hf hb)as[hw _].
    pose proof(SourceFrame.wscoped_range _ _ hw);lia.
  - rewrite CachedStoredFrames.levels_bound;exact hb.
  - exact(NestContainerGeometry.images hi grp ds params members).
Qed.
Theorem frame:forall prog us ds grp st out,
  nestFrame ctx ops env rec prog(hiAt ctx(length prog))us ds(length ds)grp st=ret out->
  grp<>[]->Name_mem(fst(hd(NAnon,ESort LZero)grp))(ctxNames ctx)=false->
  fst(hd(NAnon,ESort LZero)grp)<>quotName->
  (exists cs,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,cs))->
  NoDup(map fst grp)->
  (forall p,In p grp->exists ni,nestInstType ctx(hiAt ctx(length prog))(mkNestKey(fst p)us ds)=ret(ni,snd p))->
  (forall p,In p(tl grp)->Name_mem(fst p)(nestBlockOf ctx(fst(hd(NAnon,ESort LZero)grp)))=true)->
  map fst grp=fst(hd(NAnon,ESort LZero)grp)::nestFrameMates ctx(fst(hd(NAnon,ESort LZero)grp))->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->ProgScoped ctx prog->NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\
  NestedPosRecords.FrameRec ops env ctx(stateCtorNfs out)prog us ds grp /\exists trees,
    PosD ops env ctx(NestedPositivity.frame prog us ds grp)trees /\NestedPosRecords.NodesIn ops env ctx st out trees.
Proof.
  intros prog us ds grp st out run nonempty outside nonquot container unique instantiated mates names params scoped cached.
  unfold nestFrame in run;apply bind_ok in run as[ty[inferred run]].
  apply bind_ok in run as[cs[group run]];apply bind_ok in run as[[normals final][walk run]];inversion run;subst out.
  assert(member_frames:Forall(fun p=>SourceFrame.Frame(hiAt ctx(length prog))(snd p))grp).
  { apply Forall_forall;intros p hp;destruct(instantiated p hp)as[ni check].
    exact(NestContainerFrames.instantiate env ctx scopes lookup _ (mkNestKey(fst p)us ds)ni(snd p)params check). }
  pose proof(crests _ us ds grp cs group params member_frames)as framed.
  destruct(NestedConstructorDerivation.constructors ops env ctx(fun _=>rec)(fun _=>derived)cs
    (rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)(hiAt ctx(length prog)+length grp)
    us ds(map fst grp)(grpHoles(hiAt ctx(length prog))grp)st normals final walk
    ltac:(rewrite progress_height;reflexivity)(progress_grow ctx prog us ds grp scoped params)framed cached)
    as[final_cache[records[trees[positive nodes]]]].
  pose proof(NestedPosFacts.group_run ctx(map fst grp)(length ds)cs group)as group_eq.
  split;[exact final_cache|split].
  - intros other check;rewrite group_eq in check;inversion check;subst other;exact records.
  - exists trees;split;[|exact nodes].
    eapply pos_frame;try eassumption;exists ty;exact inferred.
Qed.
End Extraction.
End NestedFrameDerivation.
Print Assumptions NestedFrameDerivation.frame.
