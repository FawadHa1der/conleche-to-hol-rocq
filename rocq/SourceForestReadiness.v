(** Readiness for one executed root-and-seed forest. Seed bindings follow
    from the actual positivity seed guard, and root crest bindings from
    checked constructor closure. No equality between separate forests is
    assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockTail
  SourceFrame SourceVariableBindings SourceOpenBindings CrestBindingSyntax CachedStoredFrames
  NestStoredConstructors NestedPosDeriv SourcePosTree SourceStackBindings SourceNodeReadyMotive SourcePassVisitForest.
Import ListNotations.
Unset Implicit Arguments.
Module SourceForestReadiness.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Section Forest.
Variables(ops:CheckerOps)(q:BlockPass)(ctx:NestCtx)(holes:list Expr)(Ready:list NestHole->Prop).
Local Abbreviation root:=(ctxParams ctx++holes).
Hypothesis depth:length root=hiAt ctx 0.
Hypothesis bound:SourceOpenBindings.Bound root.
Hypothesis hole_count:length(ctxNames ctx)=length holes.
Hypothesis hole_run:nestHoles ctx=Some holes.
Hypothesis ready:Ready[].
Hypothesis derived:forall j ts,PosD ops(passEnv q)ctx j ts->SourceNodeReadyMotive.Result ctx root Ready j ts.
Hypothesis closed:Forall(Forall(fun ca=>NestStoredConstructors.Closed(fst ca)))(passCtors q).
Lemma seed_known:forall key ts,PosD ops(passEnv q)ctx(seed key)ts->
  Forall(SourceVariableBindings.Known root)(keyArgs key).
Proof.
  intros key ts deriv;inversion deriv;subst;cbn[keyArgs];apply Forall_forall;intros e inside i ty leaf.
  match goal with h:forall x,In x ds->SeedLeaves ctx x|-_=>
    destruct(h e inside holes hole_run(i,ty)leaf)as[a[member belongs]] end.
  exact(SourceOpenBindings.self root bound a member i ty belongs).
Qed.
Lemma crest_known:forall cv nf cs crest,In cs(passCtors q)->In(cv,nf)cs->
  nestCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
    (instantiateLevels(cv_lparams cv)(map LParam(ctxLps ctx))(cv_type cv))=Some crest->
  SourceFrame.Frame(hiAt ctx 0)crest /\SourceVariableBindings.Known root crest.
Proof.
  intros cv nf cs crest group member run.
  destruct(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)closed cs group)(cv,nf)member)as[free bounded].
  cbn[fst]in free,bounded.
  assert(range:fvarRange(instantiateLevels(cv_lparams cv)(map LParam(ctxLps ctx))(cv_type cv))<=length root).
  { pose proof(CachedStoredFrames.closed_levels 0(cv_lparams cv)(map LParam(ctxLps ctx))(cv_type cv)free bounded)as[scope _].
    pose proof(SourceFrame.wscoped_range _ _ scope);lia. }
  assert(zero:bvarBound(instantiateLevels(cv_lparams cv)(map LParam(ctxLps ctx))(cv_type cv))=0)
    by(rewrite CachedStoredFrames.levels_bound;exact bounded).
  split.
  - rewrite <-depth;exact(CrestBindingSyntax.frame _ _ _ _ _ _ hole_count range zero bound run).
  - exact(CrestBindingSyntax.known _ _ _ _ _ _ root hole_count range zero(SourceOpenBindings.self root bound)run).
Qed.
Theorem executed:forall ts,SourcePassVisitForest.Execution ops q ctx holes ts->SourceNodeReadyMotive.Forest ctx root Ready ts.
Proof.
  intros ts[roots[seeds[-> [root_runs seed_runs]]]].
  apply SourceNodeReadyMotive.append.
  - assert(all:forall cs visits,In cs(passCtors q)->
      PosD ops(passEnv q)ctx(ctors[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs)visits->
      SourceNodeReadyMotive.Forest ctx root Ready visits).
    { intros cs visits inside walk;pose proof(derived _ _ walk)as proof.
      cbn[SourceNodeReadyMotive.Result]in proof;unfold SourceNodeReadyMotive.Rows in proof.
      rewrite SourceStackBindings.empty in proof.
      apply(proof ready depth bound);intros cv nf crest member run;exact(crest_known cv nf cs crest inside member run). }
    clear seed_runs;revert all;induction root_runs;intro all;cbn[concat];[constructor|].
    apply SourceNodeReadyMotive.append;[apply(all x y);[left;reflexivity|exact H]|].
    apply IHroot_runs;[inversion closed;assumption|].
    intros cs visits inside walk;apply(all cs visits);[right;exact inside|exact walk].
  - clear root_runs;induction seed_runs;cbn[concat];[constructor|].
    apply SourceNodeReadyMotive.append;[|exact IHseed_runs].
    exact(derived _ _ H ready bound(seed_known _ _ H)).
Qed.
End Forest.
End SourceForestReadiness.
Print Assumptions SourceForestReadiness.executed.
