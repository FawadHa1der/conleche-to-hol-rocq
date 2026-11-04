(** Index universes are chosen after restricting the checker valuation
    to declaration parameters. Stored index syntax has exactly that support,
    so the inferred bound transfers back to the original valuation. This is
    the upstream restricted idxUniv construction, not a new index assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts HoleMono FlatTeleAcc TupleTower SourceClaims DeclaredValueLevels InductiveValueTransfer CheckedIndexSorts CheckedIndexBounds.
Import ListNotations.
Unset Implicit Arguments.
Module RestrictedIndexBounds.
Import BlockInstallation BlockPositivity.
Lemma strip_defined:forall n e fs tail,InductiveBlocks.stripPis n e=Some(fs,tail)->forall ks,
  allLevelParamsDefined ks e=true->DeclaredValueLevels.FieldsDefined ks fs /\allLevelParamsDefined ks tail=true.
Proof.
  induction n;intros e fs tail hs ks hd;cbn[InductiveBlocks.stripPis]in hs.
  - inversion hs;subst;split;[intros a ha;contradiction|exact hd].
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[gs leaf]|]eqn:hh;try discriminate;inversion hs;subst fs leaf.
    cbn[allLevelParamsDefined]in hd;apply andb_true_iff in hd as[ha hb].
    destruct(IHn _ _ _ hh ks hb)as[hfs ht];split;[intros a[he|he];[subst;exact ha|apply hfs;exact he]|exact ht].
Qed.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env).
Local Abbreviation cval:=(em_cval model).
Lemma transfer:forall fs phi psi,
  InductiveValueTransfer.FieldsEq C M H cval cval env env phi psi fs->forall rho w,
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi rho fs)<->
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env psi rho fs).
Proof.
  induction fs as[|a fs ih];intros phi psi he rho w;[tauto|].
  cbn[TupleTowers.teleOfFields TupleTowers.BoundS];pose proof(he a(or_introl eq_refl)rho)as ha;unfold ST in *;rewrite ha.
  apply and_iff_compat_l;split;intros h x hx.
  - apply(proj1(ih phi psi(fun e hi=>he e(or_intror hi))(push x rho)w));exact(h x hx).
  - apply(proj2(ih phi psi(fun e hi=>he e(or_intror hi))(push x rho)w));exact(h x hx).
Qed.
Variables(ops:CheckerOps).
Hypothesis infer:forall phi d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall phi d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem checked:forall ks np ni e fvs leaf ps body ids tail s sorts,
  hasFvar e=false->bvarBound e=0->allLevelParamsDefined ks e=true->
  (forall phi rho,WellDenoted cval env phi rho e /\IsTy(interp cval env phi rho e))->
  openPisAtFvars(np+ni)e 0=Some(fvs,leaf)->
  InductiveBlocks.stripPis np e=Some(ps,body)->InductiveBlocks.stripPis ni body=Some(ids,tail)->
  checkStructFieldSortsI ops env true false s np(skipn np fvs)[]ni=ret sorts->forall phi rho values,
  HoleMonotonicity.SpineFit cval env phi rho ps values->
  TupleTowers.BoundS C M(Level_eval phi(CheckedIndexSorts.restricted ks sorts))
    (TupleTowers.teleOfFields C M H cval env phi(HoleMonotonicity.consList values rho)ids).
Proof.
  intros ks np ni e fvs leaf ps body ids tail s sorts hc hb hd ht ho hp hi hr phi rho values hfit.
  destruct(strip_defined _ _ _ _ hp ks hd)as[hps hbody];destruct(strip_defined _ _ _ _ hi ks hbody)as[hids htail].
  pose proof(DeclaredValueLevels.fields_read C M H cval env ks(em_cval_congr model)ps hps phi)as hpsread.
  pose proof(DeclaredValueLevels.fields_read C M H cval env ks(em_cval_congr model)ids hids phi)as hiread.
  unfold CheckedIndexSorts.restricted;rewrite Level_eval_subst.
  apply(proj1(transfer ids _ _ hiread _ _)).
  apply(CheckedIndexBounds.checked C M H env model _ ops(infer _)(sort _)np ni e fvs leaf ps body ids tail s sorts hc hb(ht _)ho hp hi hr rho values).
  exact(proj2(InductiveValueTransfer.spineFit_transfer C M H cval cval env env _ phi ps hpsread values rho rho ltac:(intro;reflexivity))hfit).
Qed.
Theorem zero:forall ks np ni e fvs leaf ps body ids tail s sorts,
  hasFvar e=false->bvarBound e=0->allLevelParamsDefined ks e=true->
  (forall phi rho,WellDenoted cval env phi rho e /\IsTy(interp cval env phi rho e))->
  openPisAtFvars(np+ni)e 0=Some(fvs,leaf)->
  InductiveBlocks.stripPis np e=Some(ps,body)->InductiveBlocks.stripPis ni body=Some(ids,tail)->
  checkStructFieldSortsI ops env true false s np(skipn np fvs)[]ni=ret sorts->forall phi rho values,
  HoleMonotonicity.SpineFit cval env phi rho ps values->Level_eval phi(CheckedIndexSorts.restricted ks sorts)=0->
  TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi(HoleMonotonicity.consList values rho)ids).
Proof.
  intros ks np ni e fvs leaf ps body ids tail s sorts hc hb hd ht ho hp hi hr phi rho values hfit hz.
  pose proof(checked ks np ni e fvs leaf ps body ids tail s sorts hc hb hd ht ho hp hi hr phi rho values hfit)as hh.
  rewrite hz in hh;exact(CheckedIndexBounds.bound_zero C M _ _ hh).
Qed.
End Bounds.
End RestrictedIndexBounds.
Print Assumptions RestrictedIndexBounds.zero.
