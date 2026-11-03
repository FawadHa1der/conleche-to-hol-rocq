(** The source retained-constructor level guard controls all expressions
    used by the semantic LFP, including its individual return indices. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity OpenTyping
  U4Slots FlatTeleAcc FlatBlockAccess DeclaredValueLevels CtorDataExtraction FieldWalkFacts FieldInvariants FlatPosMono.
Import ListNotations.
Unset Implicit Arguments.
Module DatumDeclaredLevels.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma close_defined:forall e ks d n,allLevelParamsDefined ks e=true->allLevelParamsDefined ks(closeN d n e)=true.
Proof.
  induction e;intros ks d k he;cbn[allLevelParamsDefined closeN]in *;try exact he;try reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[hab hc];apply andb_true_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;exact he.
Qed.
Lemma mkPis_defined:forall fs e ks,allLevelParamsDefined ks(InductiveBlocks.mkPis fs e)=true->
  DeclaredValueLevels.FieldsDefined ks fs /\ allLevelParamsDefined ks e=true.
Proof.
  induction fs;intros e ks he;cbn[InductiveBlocks.mkPis allLevelParamsDefined]in he.
  - split;[intros x hx;contradiction|exact he].
  - apply andb_true_iff in he as[ha hb];destruct(IHfs e ks hb)as[hfs hr];split;[intros x[<-|hx];[exact ha|apply hfs;exact hx]|exact hr].
Qed.
Lemma arguments_defined:forall e ks,allLevelParamsDefined ks e=true->
  DeclaredValueLevels.FieldsDefined ks(getAppArgs e).
Proof.
  induction e;intros ks he x hx;cbn[getAppArgs]in hx;try contradiction.
  apply in_app_iff in hx as[hx|hx];apply andb_true_iff in he as[hf ha].
  - exact(IHe1 ks hf x hx).
  - destruct hx as[<-|hx];[exact ha|contradiction].
Qed.
Lemma getAppArgs_closeN:forall e d n,getAppArgs(closeN d n e)=map(closeN d n)(getAppArgs e).
Proof. induction e;intros;cbn[closeN getAppArgs];try reflexivity;rewrite IHe1,map_app;reflexivity. Qed.
Theorem datum_defined:forall ctx d ks,
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  fvarRange(FlatBlockAccessibility.datumResult d)<=hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d)->
  length(FlatBlockAccessibility.datumNormals d)=FlatBlockAccessibility.datumN d->
  allLevelParamsDefined ks(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))=true->
  DeclaredValueLevels.FieldsDefined ks(FlatBlockAccessibility.normalFields ctx d) /\
  DeclaredValueLevels.FieldsDefined ks(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros ctx d ks hs hr hn hd.
  pose proof(close_defined _ ks(hiAt ctx 0)0 hd)as hc.
  change(allLevelParamsDefined ks(readAt(hiAt ctx 0)(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)))=true)in hc.
  rewrite(ConstructorU4Slots.closeN_telescope _ _ _ hs hr),hn in hc.
  destruct(mkPis_defined _ _ _ hc)as[hf ht];split;[exact hf|].
  intros e he;unfold FlatBlockAccessibility.resultIndices in he;apply in_map_iff in he as[arg[<- ha]].
  apply(arguments_defined _ ks ht).
  unfold readAt;rewrite getAppArgs_closeN;apply in_map;exact ha.
Qed.
Theorem checked_levels:forall ops env ctx cs outs,
  checkAbsCtorSorts ops env ctx cs outs=ret tt->forall j ca out,
  nth_error cs j=Some ca->nth_error outs j=Some out->allLevelParamsDefined(ctxLps ctx)(snd out)=true.
Proof.
  intros ops env ctx cs;induction cs as[|ca cs ih];intros[|out outs]hr[|j]c o hc ho;cbn[nth_error]in hc,ho;try discriminate.
  - cbn[checkAbsCtorSorts]in hr;apply bind_ok in hr as[[][hg hr]];apply guard_ok in hg as[hg _];inversion hc;inversion ho;subst;exact hg.
  - cbn[checkAbsCtorSorts]in hr;apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[xq[hq hr]];apply bind_ok in hr as[us[hu hr]].
    exact(ih outs hr j c o hc ho).
Qed.
Theorem checked_groups:forall ops env ctx css outs,
  checkAbsCtorSortsAll ops env ctx css outs=ret tt->forall m cs os,
  nth_error css m=Some cs->nth_error outs m=Some os->checkAbsCtorSorts ops env ctx cs os=ret tt.
Proof.
  intros ops env ctx css;induction css as[|cs css ih];intros[|os oss]hr[|m]c o hc ho;cbn[nth_error]in hc,ho;try discriminate.
  - cbn[checkAbsCtorSortsAll]in hr;apply bind_ok in hr as[[][hs hr]];inversion hc;inversion ho;subst;exact hs.
  - cbn[checkAbsCtorSortsAll]in hr;apply bind_ok in hr as[[][hs hr]];exact(ih oss hr m c o hc ho).
Qed.
Section Matched.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Hypothesis whnf:FlatPositivityMono.WhnfTypeReading cval env phi ops.
Theorem matched_defined:forall holes ca out d,
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->
  FlatPositivityMono.Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  allLevelParamsDefined(ctxLps ctx)(snd out)=true->
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.normalFields ctx d) /\
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros holes ca out d[[hd rest][hn[ho hm]]]hs hl;rewrite ho in hl;cbn[snd]in hl.
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx [] whnf _ _ _ _ _ _ _ hd hs)as[ha[hfs hrest]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hd)as[h1[h2 h3]].
  apply datum_defined;[exact hfs|rewrite h3;exact(proj1 hrest)|exact h3|exact hl].
Qed.
End Matched.
End DatumDeclaredLevels.
Print Assumptions DatumDeclaredLevels.datum_defined.
