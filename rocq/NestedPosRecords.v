(** Exact constructor-record provenance carried by nested positivity.
    A cached frame includes the actual normal-form table entries and
    its children's records, as required by the later auxiliary recursor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedPosFunctional.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPosRecords.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Records.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition CtorsRec(tbl:list NestCtorNf)prog hi us ds names holes cs:Prop:=
  forall x,In x cs->forall crest ks nds cur trees,
  nestCrest names us ds holes(instantiateLevels(cv_lparams(fst x))us(cv_type(fst x)))=Some crest->
  PosD ops env ctx(tele prog hi(snd x)0 crest ks nds cur)trees->
  In(nestCtorNf ctx prog hi us ds(fst x)nds cur)tbl.
Definition FrameRec(tbl:list NestCtorNf)prog us ds grp:Prop:=
  forall cs,groupCtors ctx(length ds)(map fst grp)=Some cs->
  CtorsRec tbl(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
    (hiAt ctx(length prog)+length grp)us ds(map fst grp)(grpHoles(hiAt ctx(length prog))grp)cs.
Inductive TreeRec(tbl:list NestCtorNf):list PosTree->Prop:=
  |tree_nil:TreeRec tbl[]
  |tree_cons:forall occ anc key grp kids rest,
    FrameRec tbl anc(keyLevels key)(keyArgs key)grp->TreeRec tbl kids->TreeRec tbl rest->
    TreeRec tbl(node occ anc key grp kids::rest).
Definition KeyDR tbl key:=exists grp trees,In(keyName key)(map fst grp) /\
  PosD ops env ctx(frame[](keyLevels key)(keyArgs key)grp)trees /\
  FrameRec tbl[](keyLevels key)(keyArgs key)grp /\TreeRec tbl trees.
Definition Cache st:=forall key,In key(stateKeys st)->
  (forall x,In x(keyArgs key)->fvarRange x<=hiAt ctx 0)->KeyDR(stateCtorNfs st)key.
Definition NodesIn st out trees:Prop:=
  (exists added,stateCtorNfs out=stateCtorNfs st++added) /\TreeRec(stateCtorNfs out)trees.
Lemma ctors_mono:forall tbl out,(forall entry,In entry tbl->In entry out)->
  forall prog hi us ds names holes cs,CtorsRec tbl prog hi us ds names holes cs->CtorsRec out prog hi us ds names holes cs.
Proof. intros tbl out more prog hi us ds names holes cs old x member crest ks nds cur trees hc hd;apply more;exact(old x member crest ks nds cur trees hc hd). Qed.
Lemma frame_mono:forall tbl out,(forall entry,In entry tbl->In entry out)->
  forall prog us ds grp,FrameRec tbl prog us ds grp->FrameRec out prog us ds grp.
Proof. intros tbl out more prog us ds grp old cs run;apply(ctors_mono tbl out more);exact(old cs run). Qed.
Lemma tree_mono:forall tbl trees,TreeRec tbl trees->forall out,
  (forall entry,In entry tbl->In entry out)->TreeRec out trees.
Proof.
  intros tbl trees recorded;induction recorded;intros out more;[constructor|].
  constructor;[exact(frame_mono tbl out more _ _ _ _ H)|apply IHrecorded1|apply IHrecorded2];exact more.
Qed.
Lemma tree_append:forall tbl trees,TreeRec tbl trees->forall rest,TreeRec tbl rest->TreeRec tbl(trees++rest).
Proof. intros tbl trees recorded;induction recorded;intros tail ht;[exact ht|cbn[List.app];constructor;auto]. Qed.
Lemma key_mono:forall tbl out,(forall entry,In entry tbl->In entry out)->forall key,KeyDR tbl key->KeyDR out key.
Proof.
  intros tbl out more key[grp[trees[member[derived[frame records]]]]];exists grp,trees;
    split;[exact member|split;[exact derived|split;[exact(frame_mono tbl out more _ _ _ _ frame)|exact(tree_mono tbl trees records out more)]]].
Qed.
Lemma cache_empty:Cache emptyState.
Proof. intros key impossible;contradiction. Qed.
Lemma cache_grow:forall st out,Cache st->stateKeys out=stateKeys st->
  (forall entry,In entry(stateCtorNfs st)->In entry(stateCtorNfs out))->Cache out.
Proof. intros st out old keys more key member bound;rewrite keys in member;apply(key_mono _ _ more);exact(old key member bound). Qed.
Lemma nodes_nil:forall st out,stateCtorNfs out=stateCtorNfs st->NodesIn st out[].
Proof. intros st out equal;split;[exists[];rewrite app_nil_r;exact equal|constructor]. Qed.
Lemma nodes_grow:forall st mid trees,NodesIn st mid trees->forall out,
  (exists added,stateCtorNfs out=stateCtorNfs mid++added)->NodesIn st out trees.
Proof.
  intros st mid trees[[before hb]records]out[after ha];split.
  - exists(before++after);rewrite ha,hb,app_assoc;reflexivity.
  - apply(tree_mono _ _ records);intros entry member;rewrite ha;apply in_app_iff;left;exact member.
Qed.
Lemma nodes_trans:forall st mid out trees rest,NodesIn st mid trees->NodesIn mid out rest->NodesIn st out(trees++rest).
Proof.
  intros st mid out trees rest first second;pose proof(nodes_grow st mid trees first out(proj1 second))as[growth records].
  split;[exact growth|apply tree_append;[exact records|exact(proj2 second)]].
Qed.
Lemma nodes_walked:forall st out trees occ anc key grp,NodesIn st out trees->
  FrameRec(stateCtorNfs out)anc(keyLevels key)(keyArgs key)grp->
  NodesIn st out[node occ anc key grp trees].
Proof. intros st out trees occ anc key grp[growth records]frame;split;[exact growth|constructor;[exact frame|exact records|constructor]]. Qed.
Lemma nodes_hit:forall st occ anc key grp trees,
  FrameRec(stateCtorNfs st)anc(keyLevels key)(keyArgs key)grp->TreeRec(stateCtorNfs st)trees->
  NodesIn st st[node occ anc key grp trees].
Proof. intros;apply nodes_walked;[split;[exists[];rewrite app_nil_r;reflexivity|exact H0]|exact H]. Qed.
End Records.
End NestedPosRecords.
Print Assumptions NestedPosRecords.nodes_trans.
