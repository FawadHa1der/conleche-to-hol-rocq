(** Resolution needed to carry generated IH readings from the positivity
    environment into the constructor environment. The only additional
    lookup is each already-installed former name; original closed fields
    and result indices use their existing finite support guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping
  FlatTeleAcc FlatBlockAccess FlatRecordedData ClassCtorFacts ResolvedBlockValues GeneratedMinorResolution.
Import ListNotations.
Unset Implicit Arguments.
Module RecordedMinorResolution.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping GeneratedMinorResolution.
Lemma replace_resolves:forall e env f,Resolves env e->(forall i h,f i=Some h->Resolves env h)->Resolves env(replaceFVars f e).
Proof.
  induction e;intros env f he hf;unfold Resolves,readAt in *;cbn[replaceFVars closeN constsResolve]in *;try exact he;try reflexivity.
  - destruct(f n)as[h|]eqn:hh;[exact(hf n h hh)|reflexivity].
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite(close_same(replaceFVars f e2)env 0 1),(close_same e2 env 0 1)in *;unfold readAt in *.
    rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite(close_same(replaceFVars f e2)env 0 1),(close_same e2 env 0 1)in *;unfold readAt in *.
    rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h12 h3];apply andb_true_iff in h12 as[h1 h2];rewrite(close_same(replaceFVars f e3)env 0 1),(close_same e3 env 0 1)in *;unfold readAt in *.
    rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply andb_true_iff in he as[hn he];rewrite hn,IHe by assumption;reflexivity.
Qed.
Lemma fields_resolve:forall fs env dep,ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields dep fs)->Forall(Resolves env)fs.
Proof.
  induction fs;intros env dep hf;[constructor|constructor].
  - apply at_resolves with dep;apply hf;left;reflexivity.
  - apply IHfs with(S dep);intros e he;apply hf;right;exact he.
Qed.
Lemma result_resolve:forall env ctx d i ty,getAppFn(FlatBlockAccessibility.datumResult d)=EFVar i ty->
  ResolvedBlockValues.FieldsResolve env(FlatBlockAccessibility.resultIndices ctx d)->Resolves env(FlatBlockAccessibility.datumResult d).
Proof.
  intros env ctx d i ty hh hr;rewrite <-(mkAppN_getApp(FlatBlockAccessibility.datumResult d)),hh.
  apply apps_resolve;[reflexivity|];apply Forall_forall;intros e he.
  apply at_resolves with(hiAt ctx 0+FlatBlockAccessibility.datumN d);apply hr;unfold FlatBlockAccessibility.resultIndices;apply in_map;exact he.
Qed.
Lemma images_resolve:forall env ctx,
  (forall name,In name(ctxNames ctx)->resolved env name=true)->Forall(Resolves env)(ctxParams ctx)->
  forall i h,nestHoleImg ctx[]i=Some h->Resolves env h.
Proof.
  intros env ctx hn hp i h hh;cbn[nestHoleImg]in hh;destruct((ctxNumParams ctx<=?i)&&(i <? hiAt ctx 0))eqn:hi;try discriminate.
  inversion hh;subst h;apply andb_true_iff in hi as[hl hu];apply Nat.leb_le in hl;apply Nat.ltb_lt in hu.
  apply apps_resolve;[apply hn;apply nth_In;unfold hiAt in hu;lia|exact hp].
Qed.
Theorem record_resolve:forall env ctx ca d i ty,
  (forall name,In name(ctxNames ctx)->resolved env name=true)->Forall(Resolves env)(ctxParams ctx)->
  ResolvedBlockValues.FieldsResolve env(FlatBlockAccessibility.normalFields ctx d)->
  ResolvedBlockValues.FieldsResolve env(FlatBlockAccessibility.resultIndices ctx d)->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar i ty->
  Resolves env(nfType(FlatRecordedData.record ctx ca d)).
Proof.
  intros env ctx ca d i ty hn hp hf hr hh;unfold FlatRecordedData.record,nestCtorNf;cbn[nfType].
  apply replace_resolves.
  - apply telescope_resolves;[apply fields_resolve with(hiAt ctx 0);exact hf|exact(result_resolve env ctx d i ty hh hr)].
  - exact(images_resolve env ctx hn hp).
Qed.
Theorem walked_resolve:forall ops classenv p tys rd ms cls ca x table sourceenv ctx d i ty,
  classCtorOf ops classenv p tys rd ms cls ca=ret x->
  (forall e,In e(majorNfs(nth cls ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  (forall name,In name(ctxNames ctx)->resolved sourceenv name=true)->Forall(Resolves sourceenv)(ctxParams ctx)->
  ResolvedBlockValues.FieldsResolve sourceenv(FlatBlockAccessibility.normalFields ctx d)->
  ResolvedBlockValues.FieldsResolve sourceenv(FlatBlockAccessibility.resultIndices ctx d)->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar i ty->Resolves sourceenv(ctorWalked x).
Proof.
  intros ops classenv p tys rd ms cls ca x table sourceenv ctx d i ty hc hsub hu hin hn hp hf hr hh.
  destruct(ClassCtorFacts.classCtorOf_walked _ _ _ _ _ _ _ _ _ table(FlatRecordedData.record ctx ca d)hc hsub hu hin eq_refl)as[hv[hcount hw]].
  rewrite hw;exact(record_resolve sourceenv ctx ca d i ty hn hp hf hr hh).
Qed.
End RecordedMinorResolution.
Print Assumptions RecordedMinorResolution.walked_resolve.
