(** The actual container-occurrence guards select the matching full
    positivity constructor. Fresh non-root frames and root-cache frames
    retain distinct ancestors and the exact recorded child forest. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceScopes
  NestContainerFrames NestContainerGeometry NestedPosDeriv NestedPosRecords
  NestedFieldDerivation NestedContainerDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedOccurrenceDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Lemma first_frames:forall d xs,Forall(SourceFrame.Frame d)xs->forall n,
  Forall(SourceFrame.Frame d)(firstn n xs).
Proof. intros d xs hs;induction hs;intros[|n];cbn;constructor;auto. Qed.
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(rec:Walk).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis derived:NestedFieldDerivation.RunDeriv ops env ctx rec.
Theorem occurrence:forall prog dep kb e w n us st kind out,
  opWhnf ops env dep e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=true->
  getAppFn w=EConst n us->Name_mem n(ctxNames ctx)=false->
  nestCont ctx ops env rec prog kb n us(getAppArgs w)st=ret(kind,out)->
  Forall(SourceFrame.Frame dep)(getAppArgs w)->ProgScoped ctx prog->NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\exists trees,
    PosD ops env ctx(field prog dep kb e kind w)trees /\NestedPosRecords.NodesIn ops env ctx st out trees.
Proof.
  intros prog dep kb e w n us st kind out normalized occurs head outside run args scoped cached.
  unfold nestCont in run;apply bind_ok in run as[[np cs][container run]];apply unwrap_ok in container.
  apply bind_ok in run as[[][valid run]];apply guard_ok in valid as[valid _].
  cbn[fst snd]in valid;apply negb_true_iff in valid;apply orb_false_iff in valid as[enough indices].
  apply Nat.ltb_ge in enough;apply negb_false_iff in indices.
  apply bind_ok in run as[[][nonquot run]];apply guard_ok in nonquot as[nonquot _];apply negb_true_iff in nonquot.
  assert(different:n<>quotName)by(intro equal;subst n;rewrite Name_eqb_refl in nonquot;discriminate).
  apply bind_ok in run as[[][bounded run]];apply guard_ok in bounded as[bounded _].
  apply bind_ok in run as[[ni cty][checked run]].
  apply bind_ok in run as[[][arity run]];apply guard_ok in arity as[arity _];apply Nat.eqb_eq in arity;cbn[fst snd]in arity,run,checked,bounded.
  assert(plen:length(firstn np(getAppArgs w))=np)by(rewrite length_firstn,Nat.min_l;lia).
  pose proof(NestContainerFrames.range_guard dep(hiAt ctx(length prog))(firstn np(getAppArgs w))
    (first_frames dep(getAppArgs w)args np)bounded)as params.
  destruct(NestedContainerDerivation.key ops env ctx rec scopes lookup derived prog kb n us(firstn np(getAppArgs w))
    cty ni cs st kind out ltac:(rewrite plen;exact run)outside different
    ltac:(rewrite plen;exact container)checked params scoped cached)
    as[-> [out_cache[grp[children[member[fresh_head[positive[records nodes]]]]]]]].
  assert(no_indices:forall x,In x(skipn np(getAppArgs w))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false).
  { intros x hx;apply negb_true_iff;exact(proj1(forallb_forall _ _)indices x hx). }
  split;[exact out_cache|].
  destruct(rootParams ctx(firstn np(getAppArgs w)))eqn:root.
  - unfold nestWalkStack in positive,records;rewrite root in positive,records.
    assert(root_bounds:forall x,In x(firstn np(getAppArgs w))->bvarBound x=0 /\fvarRange x<=hiAt ctx 0).
    { intros x hx;split;[exact(proj1(proj2(proj1(Forall_forall _ _)params x hx)))|].
      apply Nat.leb_le;exact(proj1(forallb_forall _ _)root x hx). }
    assert(root_scoped:forall x,In x(firstn np(getAppArgs w))->SourceFrame.WScoped(hiAt ctx 0)x).
    { intros x hx;apply(NestContainerFrames.range_scoped x(hiAt ctx(length prog)));
        [exact(proj1(proj1(Forall_forall _ _)params x hx))|exact(proj2(root_bounds x hx))]. }
    exists[node prog[](mkNestKey n us(firstn np(getAppArgs w)))grp children];split.
    + eapply pos_cont_hit;[exact normalized|exact occurs|exact head|exact outside|exact container|exact arity|exact different|
        exact no_indices|exact root_bounds|exact root_scoped|exact checked|exact member|exact positive].
    + exact(NestedPosRecords.nodes_walked ops env ctx st out children prog[]
        (mkNestKey n us(firstn np(getAppArgs w)))grp nodes records).
  - unfold nestWalkStack in positive,records;rewrite root in positive,records.
    assert(local_bounds:forall x,In x(firstn np(getAppArgs w))->bvarBound x=0 /\fvarRange x<=hiAt ctx(length prog)).
    { intros x hx;destruct(proj1(Forall_forall _ _)params x hx)as[hw[hb hl]];split;[exact hb|exact(SourceFrame.wscoped_range _ _ hw)]. }
    assert(local_scoped:forall x,In x(firstn np(getAppArgs w))->SourceFrame.WScoped(hiAt ctx(length prog))x)
      by(intros x hx;exact(proj1(proj1(Forall_forall _ _)params x hx))).
    exists[node prog prog(mkNestKey n us(firstn np(getAppArgs w)))grp children];split.
    + eapply pos_cont_new;[exact normalized|exact occurs|exact head|exact outside|exact container|exact arity|exact different|
        exact no_indices|exact local_bounds|exact local_scoped|exact checked|exact(fresh_head eq_refl)|exact scoped|exact positive].
    + exact(NestedPosRecords.nodes_walked ops env ctx st out children prog prog
        (mkNestKey n us(firstn np(getAppArgs w)))grp nodes records).
Qed.
End Extraction.
End NestedOccurrenceDerivation.
Print Assumptions NestedOccurrenceDerivation.occurrence.
