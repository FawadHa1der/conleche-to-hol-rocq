(** Source ExprOpsC level substitution and definedness cutoffs, at their
    exact structural metadata values. Unlisted parameters remain parameters;
    the model's totalized instL is used only after separate scope/arity laws. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax LevelCompare BlockInstall CachedStored.
Import ListNotations.
Unset Implicit Arguments.
Module CachedLevelSubstitution.
Import BlockInstallation.
Fixpoint levelHasParam l:=match l with
  |LZero=>false|LParam _=>true|LSucc l=>levelHasParam l
  |LMax l r|LIMax l r=>levelHasParam l ||levelHasParam r end.
Fixpoint hasLP e:=match e with
  |EBVar _|ELit _=>false|EFVar _ ty=>hasLP ty|ESort l=>levelHasParam l
  |EConst _ us=>existsb levelHasParam us
  |EApp a b|ELam a b|EForall a b=>hasLP a ||hasLP b
  |ELet ty v b=>hasLP ty ||hasLP v ||hasLP b|EProj _ _ e=>hasLP e end.
Lemma no_level_params:forall l,levelHasParam l=false ->forall ks us,UniverseCompare.subst ks us l=l.
Proof.
  induction l;intros h ks us;cbn[levelHasParam]in h;cbn[UniverseCompare.subst];try reflexivity;try discriminate.
  - rewrite IHl by exact h;reflexivity.
  - apply orb_false_iff in h as[hl hr];rewrite IHl1 by exact hl;rewrite IHl2 by exact hr;reflexivity.
  - apply orb_false_iff in h as[hl hr];rewrite IHl1 by exact hl;rewrite IHl2 by exact hr;reflexivity.
Qed.
Lemma no_list_params:forall ls,existsb levelHasParam ls=false ->forall ks us,
  map(UniverseCompare.subst ks us)ls=ls.
Proof.
  induction ls as[|l ls ih];intros h ks us;[reflexivity|].
  cbn[existsb]in h;apply orb_false_iff in h as[hl ht];cbn[map];rewrite no_level_params by exact hl;rewrite ih by exact ht;reflexivity.
Qed.
Lemma no_expr_params:forall e,hasLP e=false ->forall ks us,instantiateLevels ks us e=e.
Proof.
  induction e;intros h ks us;cbn[hasLP]in h;cbn[instantiateLevels];try reflexivity.
  - rewrite IHe by exact h;reflexivity.
  - rewrite no_level_params by exact h;reflexivity.
  - rewrite no_list_params by exact h;reflexivity.
  - apply orb_false_iff in h as[ha hb];rewrite IHe1 by exact ha;rewrite IHe2 by exact hb;reflexivity.
  - apply orb_false_iff in h as[ha hb];rewrite IHe1 by exact ha;rewrite IHe2 by exact hb;reflexivity.
  - apply orb_false_iff in h as[ha hb];rewrite IHe1 by exact ha;rewrite IHe2 by exact hb;reflexivity.
  - apply orb_false_iff in h as[hab hc];apply orb_false_iff in hab as[ha hb].
    rewrite IHe1 by exact ha;rewrite IHe2 by exact hb;rewrite IHe3 by exact hc;reflexivity.
  - rewrite IHe by exact h;reflexivity.
Qed.
Fixpoint instLevelParamsP ks us e:=if hasLP e then match e with
  |EBVar _|ELit _=>e|EFVar i ty=>EFVar i(instLevelParamsP ks us ty)
  |ESort l=>ESort(UniverseCompare.subst ks us l)
  |EConst n ls=>EConst n(map(UniverseCompare.subst ks us)ls)
  |EApp a b=>EApp(instLevelParamsP ks us a)(instLevelParamsP ks us b)
  |ELam a b=>ELam(instLevelParamsP ks us a)(instLevelParamsP ks us b)
  |EForall a b=>EForall(instLevelParamsP ks us a)(instLevelParamsP ks us b)
  |ELet ty v b=>ELet(instLevelParamsP ks us ty)(instLevelParamsP ks us v)(instLevelParamsP ks us b)
  |EProj n i e=>EProj n i(instLevelParamsP ks us e)end else e.
Theorem substitution_correct:forall e ks us,instLevelParamsP ks us e=instantiateLevels ks us e.
Proof.
  induction e;intros ks us;cbn[instLevelParamsP];destruct(hasLP _)eqn:hl.
  all:try(symmetry;apply no_expr_params;exact hl).
  all:cbn[instantiateLevels];try reflexivity;f_equal;auto.
Qed.
Lemma no_level_defined:forall l,levelHasParam l=false ->forall ps,Level_allParamsDefined ps l=true.
Proof.
  induction l;intros h ps;cbn[levelHasParam]in h;cbn[Level_allParamsDefined];try reflexivity;try discriminate.
  - apply IHl;exact h.
  - apply orb_false_iff in h as[ha hb];rewrite IHl1 by exact ha;apply IHl2;exact hb.
  - apply orb_false_iff in h as[ha hb];rewrite IHl1 by exact ha;apply IHl2;exact hb.
Qed.
Lemma no_list_defined:forall ls,existsb levelHasParam ls=false ->forall ps,forallb(Level_allParamsDefined ps)ls=true.
Proof.
  induction ls as[|l ls ih];intros h ps;[reflexivity|].
  cbn[existsb]in h;apply orb_false_iff in h as[hl ht];cbn[forallb];rewrite no_level_defined by exact hl;apply ih;exact ht.
Qed.
Lemma no_expr_defined:forall e,hasLP e=false ->forall ps,allLevelParamsDefined ps e=true.
Proof.
  induction e;intros h ps;cbn[hasLP]in h;cbn[allLevelParamsDefined];try reflexivity.
  - apply IHe;exact h.
  - apply no_level_defined;exact h.
  - apply no_list_defined;exact h.
  - apply orb_false_iff in h as[ha hb];rewrite IHe1 by exact ha;apply IHe2;exact hb.
  - apply orb_false_iff in h as[ha hb];rewrite IHe1 by exact ha;apply IHe2;exact hb.
  - apply orb_false_iff in h as[ha hb];rewrite IHe1 by exact ha;apply IHe2;exact hb.
  - apply orb_false_iff in h as[hab hc];apply orb_false_iff in hab as[ha hb].
    rewrite IHe1 by exact ha;rewrite IHe2 by exact hb;apply IHe3;exact hc.
  - apply IHe;exact h.
Qed.
Fixpoint allLevelParamsDefinedP ps e:=if hasLP e then match e with
  |EBVar _|ELit _=>true|EFVar _ ty=>allLevelParamsDefinedP ps ty
  |ESort l=>Level_allParamsDefined ps l|EConst _ us=>forallb(Level_allParamsDefined ps)us
  |EApp a b|ELam a b|EForall a b=>allLevelParamsDefinedP ps a &&allLevelParamsDefinedP ps b
  |ELet ty v b=>allLevelParamsDefinedP ps ty &&allLevelParamsDefinedP ps v &&allLevelParamsDefinedP ps b
  |EProj _ _ e=>allLevelParamsDefinedP ps e end else true.
Theorem defined_correct:forall e ps,allLevelParamsDefinedP ps e=allLevelParamsDefined ps e.
Proof.
  induction e;intro ps;cbn[allLevelParamsDefinedP];destruct(hasLP _)eqn:hl.
  all:try(symmetry;apply no_expr_defined;exact hl).
  all:cbn[allLevelParamsDefined];try reflexivity;congruence.
Qed.
Example missing_parameter_remains:forall n,instLevelParamsP[][](ESort(LParam n))=ESort(LParam n).
Proof. reflexivity. Qed.
Example raw_stored_type_keeps_unlisted_parameter:forall n p,
  CachedStored.typeAt(fun _=>Some(CIAxiom(mkConstantVal n[](ESort(LParam p)))))(n,[])=ret(ESort(LParam p)).
Proof. reflexivity. Qed.
End CachedLevelSubstitution.
Print Assumptions CachedLevelSubstitution.substitution_correct.
Print Assumptions CachedLevelSubstitution.defined_correct.
