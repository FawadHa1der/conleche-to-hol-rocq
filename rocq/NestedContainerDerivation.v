(** Fresh and cached container traversals retain an actual derived frame
    and every constructor normal form used by that frame. Cache acceptance
    records all mutual members; cache hits use exact key equality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceScopes FormerCheckFacts
  NestGroupFacts NestContainerGeometry NestedPosDeriv NestedPosRecords NestedCacheFacts
  NestedFieldDerivation NestedFrameDerivation NestedInstantiationDepth.
Import ListNotations.
Unset Implicit Arguments.
Module NestedContainerDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(rec:Walk).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis derived:NestedFieldDerivation.RunDeriv ops env ctx rec.
Definition Witness prog n us ds cty st out:=exists grp trees,
  In n(map fst grp) /\
  (rootParams ctx ds=false->hd_error grp=Some(n,cty)) /\
  PosD ops env ctx(frame(nestWalkStack ctx prog ds)us ds grp)trees /\
  NestedPosRecords.FrameRec ops env ctx(stateCtorNfs out)(nestWalkStack ctx prog ds)us ds grp /\
  NestedPosRecords.NodesIn ops env ctx st out trees.
Theorem fresh:forall prog kb n us ds cty ni cs st kind out,
  nestContNew ctx ops env rec prog kb n us ds(length ds)cty st=ret(kind,out)->
  Name_mem n(ctxNames ctx)=false->n<>quotName->nestContainer ctx n=Some(length ds,cs)->
  nestInstType ctx(hiAt ctx(length prog))(mkNestKey n us ds)=ret(ni,cty)->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->ProgScoped ctx prog->NestedPosRecords.Cache ops env ctx st->
  kind=Nested(negb(kb=?0)) /\NestedPosRecords.Cache ops env ctx out /\Witness prog n us ds cty st out.
Proof.
  intros prog kb n us ds cty ni cs st kind out run outside nonquot container checked params scoped cached.
  unfold nestContNew in run;apply bind_ok in run as[grp[grow run]].
  apply bind_ok in run as[mid[walk run]];inversion run;subst kind out;split;[reflexivity|].
  pose(wp:=nestWalkStack ctx prog ds).
  pose(active:=mkNestState(stateKeys st)(map(fun p=>mkNestKey(fst p)us ds)grp++stateActive st)(stateCtorNfs st)).
  assert(wscoped:ProgScoped ctx wp).
  { unfold wp,nestWalkStack;destruct(rootParams ctx ds);[intros i h impossible;destruct i;discriminate|exact scoped]. }
  pose proof(NestContainerGeometry.parameters ctx prog ds params)as wp_params.
  pose proof(NestedInstantiationDepth.stack ctx prog ds(mkNestKey n us ds)ni cty checked)as wp_checked.
  destruct(NestGroupFacts.group ctx n(hiAt ctx(length wp))us ds cty grp ni wp_checked grow)
    as[head[names[unique[members instantiated]]]].
  assert(head_value:fst(hd(NAnon,ESort LZero)grp)=n)by(destruct grp;[discriminate|inversion head;reflexivity]).
  assert(tail_members:forall p,In p(tl grp)->Name_mem(fst p)(nestBlockOf ctx n)=true).
  { intros p member;destruct grp as[|first rest];[contradiction|].
    cbn[hd_error]in head;inversion head;subst first;cbn[tl]in member.
    assert(in_group:In(fst p)(map fst((n,cty)::rest)))by(right;apply in_map;exact member).
    destruct(proj1(members(fst p))in_group)as[equal|belongs].
    - cbn[map fst]in unique;inversion unique as[|? ? absent _].
      exfalso;apply absent;rewrite <-equal;apply in_map;exact member.
    - apply FormerCheckFacts.name_mem_true;exact belongs. }
  assert(active_cache:NestedPosRecords.Cache ops env ctx active)by(exact cached).
  destruct(NestedFrameDerivation.frame ops env ctx rec scopes lookup derived wp us ds grp active mid walk
    ltac:(intro empty;rewrite empty in head;discriminate)
    ltac:(rewrite head_value;exact outside)ltac:(rewrite head_value;exact nonquot)
    ltac:(rewrite head_value;exists cs;exact container)unique
    ltac:(intros p hp;exact(proj1(Forall_forall _ _)instantiated p hp))
    ltac:(rewrite head_value;exact tail_members)ltac:(rewrite head_value;exact names)
    wp_params wscoped active_cache)as[mid_cache[frame_records[trees[positive nodes]]]].
  assert(root_cache:NestedPosRecords.Cache ops env ctx
    (mkNestState(if rootParams ctx ds then nestAcceptGroup us ds grp(stateKeys mid)else stateKeys mid)
      (stateActive st)(stateCtorNfs mid))).
  { destruct(rootParams ctx ds)eqn:root;[|exact mid_cache].
    assert(wp_empty:wp=[])by(unfold wp,nestWalkStack;rewrite root;reflexivity).
    rewrite wp_empty in positive,frame_records.
    intros key member bound;cbn[stateKeys]in member.
    destruct(NestedCacheFacts.accepted_keys grp us ds(stateKeys mid)key member)as[old|[name[ty[belongs equal]]]].
    - exact(mid_cache key old bound).
    - subst key;exists grp,trees;split.
      + change(In name(map fst grp));apply in_map with(f:=@fst Name Expr)in belongs;exact belongs.
      + split;[exact positive|split;[exact frame_records|exact(proj2 nodes)]]. }
  split;[exact root_cache|exists grp,trees;split].
  - rewrite names;left;reflexivity.
  - split;[intro unused;exact head|split;[exact positive|split;[exact frame_records|exact nodes]]].
Qed.
Theorem key:forall prog kb n us ds cty ni cs st kind out,
  nestContKey ctx ops env rec prog kb n us ds(length ds)cty st=ret(kind,out)->
  Name_mem n(ctxNames ctx)=false->n<>quotName->nestContainer ctx n=Some(length ds,cs)->
  nestInstType ctx(hiAt ctx(length prog))(mkNestKey n us ds)=ret(ni,cty)->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->ProgScoped ctx prog->NestedPosRecords.Cache ops env ctx st->
  kind=Nested(negb(kb=?0)) /\NestedPosRecords.Cache ops env ctx out /\Witness prog n us ds cty st out.
Proof.
  intros prog kb n us ds cty ni cs st kind out run outside nonquot container checked params scoped cached.
  unfold nestContKey in run;destruct(existsb _ (stateActive st));[discriminate|].
  destruct(rootParams ctx ds&&existsb(keyEq(mkNestKey n us ds))(stateKeys st))eqn:hit.
  - inversion run;subst kind out;apply andb_true_iff in hit as[root found].
    pose proof(NestedCacheFacts.hit _ _ found)as member.
    assert(bounds:forall x,In x ds->fvarRange x<=hiAt ctx 0).
    { intros x hx;apply Nat.leb_le;exact(proj1(forallb_forall _ _)root x hx). }
    destruct(cached(mkNestKey n us ds)member bounds)as[grp[trees[belongs[positive[records nodes]]]]].
    split;[reflexivity|split;[exact cached|exists grp,trees;split;[exact belongs|]]].
    split;[intro bad;congruence|].
    unfold nestWalkStack;rewrite root;split;[exact positive|split;[exact records|]].
    split;[exists[];rewrite app_nil_r;reflexivity|exact nodes].
  - exact(fresh prog kb n us ds cty ni cs st kind out run outside nonquot container checked params scoped cached).
Qed.
End Extraction.
End NestedContainerDerivation.
Print Assumptions NestedContainerDerivation.key.
