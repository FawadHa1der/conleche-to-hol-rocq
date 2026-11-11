(** Constructor walks produce the full positivity derivation and the
    exact normal forms recorded by the executable walker. The input
    crest-frame premise is purely syntactic and is discharged from the
    stored declarations and the frame's actual replacement variables. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame
  NestedPosDeriv NestedPosFunctional NestedPosRecords NestedFieldDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(rec:Expr->Walk).
Hypothesis derived:forall crest,NestedFieldDerivation.RunDeriv ops env ctx(rec crest).
Definition CrestFrames hi us ds names holes(cs:list(ConstantVal*nat)):=forall cv nf,In(cv,nf)cs->forall crest,
  nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->SourceFrame.Frame hi crest.
Theorem constructors:forall cs prog hi us ds names holes st normals out,
  nestCtors ctx ops env rec prog hi us ds names holes cs st=ret(normals,out)->
  hiAt ctx(length prog)<=hi->ProgScoped ctx prog->CrestFrames hi us ds names holes cs->
  NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\
  NestedPosRecords.CtorsRec ops env ctx(stateCtorNfs out)prog hi us ds names holes cs /\
  exists trees,PosD ops env ctx(ctors prog hi us ds names holes cs)trees /\
    NestedPosRecords.NodesIn ops env ctx st out trees.
Proof.
  induction cs as[|[cv nf]cs ih];intros prog hi us ds names holes st normals out run lower scoped frames cached.
  - cbn[nestCtors]in run;inversion run;subst;split;[exact cached|split].
    + intros x impossible;contradiction.
    + exists[];split;[constructor|apply NestedPosRecords.nodes_nil;reflexivity].
  - cbn[nestCtors]in run.
    apply bind_ok in run as[[][distinct run]];apply guard_ok in distinct as[distinct _].
    apply bind_ok in run as[crest[crest_run run]];apply unwrap_ok in crest_run.
    apply bind_ok in run as[ty[typed run]];apply bind_ok in run as[sv[sorted run]].
    apply bind_ok in run as[[ks[nds[cur mid]]][walk run]].
    apply bind_ok in run as[[][unused run]];apply guard_ok in unused as[unused _];apply negb_true_iff in unused.
    apply bind_ok in run as[[][result run]];apply guard_ok in result as[result _];apply andb_true_iff in result as[head indices].
    apply bind_ok in run as[[rest final][tail run]];inversion run;subst normals out.
    destruct(NestedFieldDerivation.fields ops env ctx(rec crest)(derived crest)nf prog hi 0 crest st ks nds cur mid walk
      ltac:(rewrite Nat.add_0_r;exact lower)ltac:(rewrite Nat.add_0_r;exact(frames cv nf(or_introl eq_refl)crest crest_run))scoped cached)
      as[mid_cache[trees[telescope records]]].
    pose(entry:=nestCtorNf ctx prog hi us ds cv nds cur).
    pose(recorded:=mkNestState(stateKeys mid)(stateActive mid)(stateCtorNfs mid++[entry])).
    assert(recorded_cache:NestedPosRecords.Cache ops env ctx recorded).
    { apply(NestedPosRecords.cache_grow ops env ctx mid recorded mid_cache eq_refl).
      intros value member;cbn[recorded stateCtorNfs];apply in_app_iff;left;exact member. }
    assert(frames_tail:CrestFrames hi us ds names holes cs).
    { intros c n member t hc;exact(frames c n(or_intror member)t hc). }
    destruct(ih prog hi us ds names holes recorded rest final tail lower scoped frames_tail recorded_cache)
      as[final_cache[tail_records[forest[tail_deriv later]]]].
    assert(grown:NestedPosRecords.NodesIn ops env ctx st recorded trees).
    { apply(NestedPosRecords.nodes_grow ops env ctx st mid trees records recorded);exists[entry];reflexivity. }
    split;[exact final_cache|split].
    + intros[c n][equal|member]other kinds fields leaf visits cr hd.
      * inversion equal;subst c n;cbn[fst snd]in cr,hd|-*.
        rewrite crest_run in cr;inversion cr;subst other.
        destruct(NestedPosFunctional.telescope ops env ctx prog hi nf 0 crest ks nds cur trees kinds fields leaf visits telescope hd)
          as[hk[hfields hleaf]];subst kinds fields leaf.
        destruct(proj1 later)as[added appended];rewrite appended;apply in_app_iff;left.
        cbn[recorded stateCtorNfs];apply in_app_iff;right;left;reflexivity.
      * exact(tail_records(c,n)member other kinds fields leaf visits cr hd).
    + exists(trees++forest);split.
      * eapply pos_ctors_cons;[exact distinct|exact crest_run|exact typed|exact sorted|exact telescope|exact unused|exact head|exact indices|exact tail_deriv].
      * exact(NestedPosRecords.nodes_trans ops env ctx st recorded final trees forest grown later).
Qed.
End Extraction.
End NestedConstructorDerivation.
Print Assumptions NestedConstructorDerivation.constructors.
