(** The ordered root data agrees with the actual constructor walk output.
    Cached nested visits retain their real provenance; deterministic PosD
    telescopes identify the normalized fields, without a flatness guard. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame
  NestedPosDeriv NestedPosFunctional NestedPosRecords NestedFieldDerivation
  NestedConstructorDerivation NestedRootData.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorOutputs.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition output ctx d:=(NestedRootData.kinds d,closeTelescope(NestedRootData.fields d)(hiAt ctx 0)(NestedRootData.result d)).
Section Runs.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(rec:Expr->Walk).
Hypothesis derived:forall crest,NestedFieldDerivation.RunDeriv ops env ctx(rec crest).
Theorem constructors:forall cs data holes,
  Forall2(NestedRootData.Matches ops env ctx holes)cs data->
  NestedConstructorDerivation.CrestFrames(hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs->
  forall st normals out,
  nestCtors ctx ops env rec[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs st=ret(normals,out)->
  NestedPosRecords.Cache ops env ctx st->normals=map(output ctx)data.
Proof.
  intros cs data holes matched;induction matched as[|[cv nf]d cs data match_head matches ih];intros frames st normals out run cached.
  - cbn[nestCtors]in run;inversion run;reflexivity.
  - destruct match_head as[source[count[unique[declared[ty0[sv0[trees0[inferred[sorted[checked[unused0[head0 indices0]]]]]]]]]]]].
    cbn[fst snd]in source,count.
    cbn[nestCtors]in run.
    apply bind_ok in run as[[][distinct run]];apply bind_ok in run as[crest[crest_run run]];apply unwrap_ok in crest_run.
    apply bind_ok in run as[ty[typed run]];apply bind_ok in run as[sv[sort run]].
    apply bind_ok in run as[[ks[nds[cur mid]]][walk run]].
    apply bind_ok in run as[[][unused run]];apply bind_ok in run as[[][result run]].
    apply bind_ok in run as[[rest final][tail run]];inversion run;subst normals out.
    destruct(NestedFieldDerivation.fields ops env ctx(rec crest)(derived crest)nf[](hiAt ctx 0)0 crest st ks nds cur mid walk
      ltac:(rewrite Nat.add_0_r;apply Nat.le_refl)ltac:(rewrite Nat.add_0_r;exact(frames cv nf(or_introl eq_refl)crest crest_run))
      ltac:(intros i h impossible;destruct i;discriminate)cached)as[mid_cache[trees[telescope records]]].
    assert(crest_equal:crest=NestedRootData.crest d).
    { rewrite source in declared;rewrite crest_run in declared;inversion declared;reflexivity. }
    rewrite crest_equal in telescope.
    rewrite count in checked.
    destruct(NestedPosFunctional.telescope ops env ctx[](hiAt ctx 0)nf 0(NestedRootData.crest d)
      ks nds cur trees(NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d)trees0 telescope checked)
      as[kinds_equal[fields_equal result_equal]].
    pose(entry:=nestCtorNf ctx[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)cv nds cur).
    pose(recorded:=mkNestState(stateKeys mid)(stateActive mid)(stateCtorNfs mid++[entry])).
    assert(recorded_cache:NestedPosRecords.Cache ops env ctx recorded).
    { apply(NestedPosRecords.cache_grow ops env ctx mid recorded mid_cache eq_refl).
      intros value inside;cbn[recorded stateCtorNfs];apply in_app_iff;left;exact inside. }
    assert(tail_frames:NestedConstructorDerivation.CrestFrames(hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs).
    { intros c n member t cr;exact(frames c n(or_intror member)t cr). }
    pose proof(ih tail_frames recorded rest final tail recorded_cache)as outputs.
    cbn[map];rewrite outputs;unfold output;rewrite kinds_equal,fields_equal,result_equal;reflexivity.
Qed.
End Runs.
End NestedConstructorOutputs.
Print Assumptions NestedConstructorOutputs.constructors.
