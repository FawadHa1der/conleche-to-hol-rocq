(** Universe support of the actual generated prefix follows from the
    generated constant's checked type. Its declared parameter names come
    from targetRecPins, including the optional elimination universe. This
    supplies identity-instance reading of the installed graph value. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts OpenTyping DeclaredValueLevels DatumDeclaredLevels FlatTeleAcc FlatBlockAccess.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRecursorLevels.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Lemma close_same:forall e ks d k,allLevelParamsDefined ks(closeN d k e)=allLevelParamsDefined ks(readAt 0 e).
Proof.
  induction e;intros ks d k;cbn[closeN readAt allLevelParamsDefined];try reflexivity.
  - rewrite(IHe1 ks d k),(IHe2 ks d k),(IHe1 ks 0 0),(IHe2 ks 0 0);reflexivity.
  - rewrite(IHe1 ks d k),(IHe2 ks d(S k)),(IHe1 ks 0 0),(IHe2 ks 0 1);reflexivity.
  - rewrite(IHe1 ks d k),(IHe2 ks d(S k)),(IHe1 ks 0 0),(IHe2 ks 0 1);reflexivity.
  - rewrite(IHe1 ks d k),(IHe2 ks d k),(IHe3 ks d(S k)),(IHe1 ks 0 0),(IHe2 ks 0 0),(IHe3 ks 0 1);reflexivity.
  - rewrite(IHe ks d k),(IHe ks 0 0);reflexivity.
Qed.
Lemma abstract_same:forall e ks i c d k,
  allLevelParamsDefined ks(closeN d k(abstract1 e i c))=allLevelParamsDefined ks(readAt 0 e).
Proof.
  induction e;intros ks i c d k;cbn[abstract1 closeN readAt allLevelParamsDefined];try reflexivity.
  - destruct(n=?i);reflexivity.
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2,(close_same e2 ks 0 1);reflexivity.
  - rewrite IHe1,IHe2,(close_same e2 ks 0 1);reflexivity.
  - rewrite IHe1,IHe2,IHe3,(close_same e3 ks 0 1);reflexivity.
  - apply IHe.
Qed.
Theorem telescope_fields:forall fs body ks dep,
  allLevelParamsDefined ks(readAt 0(closeTelescope fs dep body))=true->
  forall d,DeclaredValueLevels.FieldsDefined ks(FlatTelescopeAccessibility.readFields d fs).
Proof.
  induction fs as[|a fs ih];intros body ks dep hl d e he;[contradiction|].
  change(allLevelParamsDefined ks(closeN 0 0 a)&&
    allLevelParamsDefined ks(closeN 0 1(abstract1(closeTelescope fs(S dep)body)dep 0))=true)in hl.
  rewrite abstract_same in hl;apply andb_true_iff in hl as[ha ht].
  destruct he as[<-|he];[unfold readAt;rewrite close_same;exact ha|exact(ih body ks(S dep)ht(S d)e he)].
Qed.
Lemma readFields_append:forall fs gs d,FlatTelescopeAccessibility.readFields d(fs++gs)=
  FlatTelescopeAccessibility.readFields d fs++FlatTelescopeAccessibility.readFields(d+length fs)gs.
Proof. induction fs;intros gs d;cbn[FlatTelescopeAccessibility.readFields List.app length];[rewrite Nat.add_0_r;reflexivity|rewrite IHfs,Nat.add_succ_r;reflexivity]. Qed.
Theorem generated_prefix:forall g c ty ks,classGenRecTy g c=Some ty->allLevelParamsDefined ks ty=true->
  DeclaredValueLevels.FieldsDefined ks(FlatTelescopeAccessibility.readFields 0(genPrefix g)).
Proof.
  intros g c ty ks hg ht;unfold classGenRecTy in hg;destruct(genMajor g c(length(genPrefix g)))as[[ifs major]|];try discriminate.
  inversion hg;subst ty.
  pose proof(telescope_fields _ _ ks 0(DatumDeclaredLevels.close_defined _ ks 0 0 ht)0)as hf.
  rewrite readFields_append in hf;intros e he;apply hf;apply in_or_app;left;exact he.
Qed.
Definition params p:=if InductiveBlocks.bs_large p then InductiveBlocks.bs_elim p::InductiveBlocks.blockLps p else InductiveBlocks.blockLps p.
Theorem pins_levels:forall p block,targetRecPins p block=ret tt->forall rc,In rc(InductiveBlocks.bs_recs p)->
  cv_lparams(InductiveBlocks.rs_cvR rc)=params p.
Proof.
  intros p block hr rc hin;unfold targetRecPins in hr;apply bind_ok in hr as[[][hl hr]];apply guard_ok in hl as[hl _].
  unfold InductiveBlocks.blockRecLpsOk in hl;rewrite forallb_forall in hl;apply list_Name_eqb_eq;exact(hl rc hin).
Qed.
Lemma level_cons:forall l ks n,Level_allParamsDefined ks l=true->Level_allParamsDefined(n::ks)l=true.
Proof.
  induction l;intros ks n' hl;cbn[Level_allParamsDefined]in *;try reflexivity;try(apply IHl;exact hl).
  - apply andb_true_iff in hl as[ha hb];rewrite IHl1,IHl2 by assumption;reflexivity.
  - apply andb_true_iff in hl as[ha hb];rewrite IHl1,IHl2 by assumption;reflexivity.
  - cbn[Name_mem];rewrite hl;apply orb_true_r.
Qed.
Lemma expr_cons:forall e ks n,allLevelParamsDefined ks e=true->allLevelParamsDefined(n::ks)e=true.
Proof.
  induction e;intros ks n' he;cbn[allLevelParamsDefined]in *;try reflexivity;try(apply IHe;exact he).
  - apply level_cons;exact he.
  - rewrite forallb_forall in *;intros u hu;apply level_cons;exact(he u hu).
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[hab hc];apply andb_true_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
Qed.
Lemma params_level:forall p l,Level_allParamsDefined(InductiveBlocks.blockLps p)l=true->Level_allParamsDefined(params p)l=true.
Proof. intros p l hl;unfold params;destruct(InductiveBlocks.bs_large p);[apply level_cons;exact hl|exact hl]. Qed.
Lemma params_expr:forall p e,allLevelParamsDefined(InductiveBlocks.blockLps p)e=true->allLevelParamsDefined(params p)e=true.
Proof. intros p e he;unfold params;destruct(InductiveBlocks.bs_large p);[apply expr_cons;exact he|exact he]. Qed.
Lemma elim_defined:forall p,Level_allParamsDefined(params p)(structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p))=true.
Proof. intro p;unfold params,structElimLevel;destruct(InductiveBlocks.bs_large p);[cbn[Level_allParamsDefined Name_mem];rewrite Name_eqb_refl;reflexivity|reflexivity]. Qed.
Theorem support:forall ops env p block g rc incoming c cv ctx ids data original,
  targetRecPins p block=ret tt->In rc(InductiveBlocks.bs_recs p)->ctxLps ctx=InductiveBlocks.blockLps p->
  classRecTyOk ops env g(InductiveBlocks.blockK p)rc incoming c=ret cv->
  DeclaredValueLevels.Support(ctxLps ctx)ctx ids data original->
  DeclaredValueLevels.Support(cv_lparams cv)ctx ids data(FlatTelescopeAccessibility.readFields 0(genPrefix g)).
Proof.
  intros ops env p block g rc incoming c cv ctx ids data original hp hrc hl ht hs.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ ht)as[_[_[_[_[hu[hgen[hc hrest]]]]]]].
  assert(hparams:cv_lparams cv=params p)by(rewrite hu;exact(pins_levels p block hp rc hrc)).
  destruct hs as[ha hi hf hr];constructor.
  - apply(generated_prefix g c(cv_type cv)(cv_lparams cv)hgen);exact(proj1(proj2(proj2(proj2(proj2(proj2 hc)))))).
  - intros m hm e he;rewrite hparams;apply params_expr;rewrite <-hl;exact(hi m hm e he).
  - intros m hm fs hfs e he;rewrite hparams;apply params_expr;rewrite <-hl;exact(hf m hm fs hfs e he).
  - intros m hm j e he;rewrite hparams;apply params_expr;rewrite <-hl;exact(hr m hm j e he).
Qed.
End GeneratedRecursorLevels.
Print Assumptions GeneratedRecursorLevels.support.
