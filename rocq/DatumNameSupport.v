(** Lookup support of the actual retained flat constructor data. The
    source positivity derivation proves the new member constants absent
    from every interpreted field and result-index expression. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenTyping FlatTeleAcc FlatBlockAccess
  ReadNameSupport FlatNameSupport.
Import ListNotations.
Unset Implicit Arguments.
Module DatumNameSupport.
Import BlockInstallation BlockPositivity OpenTyping FlatBlockAccessibility.
Lemma read_resolves:forall env dep es,forallb(ReadNameSupport.resolves env)es=true->
  ReadNameSupport.Fields env(FlatTelescopeAccessibility.readFields dep es).
Proof.
  intros env dep es;revert dep;induction es as[|a es ih];intros dep hr e he;[contradiction|].
  cbn[forallb]in hr;apply andb_true_iff in hr as[ha hs];cbn[FlatTelescopeAccessibility.readFields]in he.
  destruct he as[<-|he];[unfold readAt;rewrite ReadNameSupport.close;exact ha|exact(ih _ hs e he)].
Qed.
Lemma read_avoids:forall names dep es,forallb(FlatNameSupport.avoids names)es=true->
  forall e,In e(FlatTelescopeAccessibility.readFields dep es)->FlatNameSupport.avoids names e=true.
Proof.
  intros names dep es;revert dep;induction es as[|a es ih];intros dep hr e he;[contradiction|].
  cbn[forallb]in hr;apply andb_true_iff in hr as[ha hs];cbn[FlatTelescopeAccessibility.readFields]in he.
  destruct he as[<-|he];[unfold readAt;rewrite FlatNameSupport.avoids_close;exact ha|exact(ih _ hs e he)].
Qed.
Section Datum.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis whnf:forall d e nf,opWhnf ops env d e=ret nf->constsResolve env e=true->constsResolve env nf=true.
Theorem current:forall d,DatumChecked ops env ctx d->constsResolve env(datumCrest d)=true->
  ReadNameSupport.Fields env(normalFields ctx d) /\
  (forall e,In e(normalFields ctx d)->FlatNameSupport.avoids(ctxNames ctx)e=true) /\
  ReadNameSupport.Fields env(resultIndices ctx d) /\
  (forall e,In e(resultIndices ctx d)->FlatNameSupport.avoids(ctxNames ctx)e=true).
Proof.
  intros d[hd[hu hret]]hc.
  destruct(FlatNameSupport.fields ops env ctx []whnf _ _ _ _ _ _ _ hd hc)as[hn[ha hr]].
  split;[apply read_resolves;exact hn|split;[apply read_avoids;exact ha|split]].
  - intros e he;unfold resultIndices in he;apply in_map_iff in he as[x[<- hx]].
    unfold readAt;rewrite ReadNameSupport.close.
    eapply forallb_forall;[apply FlatNameSupport.resolves_args;exact hr|exact hx].
  - intros e he;unfold resultIndices in he;apply in_map_iff in he as[x[<- hx]].
    unfold readAt;rewrite FlatNameSupport.avoids_close.
    apply forallb_forall with(x:=x)in hret;[|exact hx];apply negb_true_iff in hret;eapply FlatNameSupport.avoids_occ;exact hret.
Qed.
Theorem previous:forall env0 d,
  (forall n,Name_mem n(ctxNames ctx)=false->resolved env n=true->resolved env0 n=true)->
  DatumChecked ops env ctx d->constsResolve env(datumCrest d)=true->
  (forall e,In e(normalFields ctx d++resultIndices ctx d)->FlatNameSupport.literals env0 e=true)->
  ReadNameSupport.Fields env0(normalFields ctx d) /\ReadNameSupport.Fields env0(resultIndices ctx d).
Proof.
  intros env0 d hb hd hc hl;destruct(current d hd hc)as[hf[ha[hr hi]]].
  split;intros e he;eapply FlatNameSupport.pullback;try exact hb.
  - exact(hf e he).
  - exact(ha e he).
  - apply hl;apply in_app_iff;left;exact he.
  - exact(hr e he).
  - exact(hi e he).
  - apply hl;apply in_app_iff;right;exact he.
Qed.
End Datum.
End DatumNameSupport.
Print Assumptions DatumNameSupport.current.
Print Assumptions DatumNameSupport.previous.
