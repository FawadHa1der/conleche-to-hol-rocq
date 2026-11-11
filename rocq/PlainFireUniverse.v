(** Case-three's actual level comparison identifies the constructor's
    frozen universe valuation with the recursor valuation on every declared
    constructor level. This uses the option-valued source comparison and
    its preserving substitution, including the declared-name inclusion. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax LevelCompare BlockInstall IotaExecution IotaRunFacts SourceLevelSupport.
Import ListNotations.
Unset Implicit Arguments.
Module PlainFireUniverse.
Import BlockInstallation.
Lemma mapped:forall phi ps xs ys,map(Level_eval phi)xs=map(Level_eval phi)ys->forall n,
  Level_substFn phi ps xs n=Level_substFn phi ps ys n.
Proof.
  intros phi ps;induction ps as[|p ps ih];intros[|x xs][|y ys]he n;
    unfold Level_substFn;cbn[Level_subst_go map]in *;try reflexivity;try discriminate.
  injection he as heq htail;destruct(Name_eqb p n);[exact heq|apply ih;exact htail].
Qed.
Lemma substituted:forall phi ps ks us n,In n ps->
  Level_substFn phi ps(map(fun p=>UniverseCompare.subst ks us(LParam p))ps)n=
  UniverseCompare.substFn phi ks us n.
Proof.
  intros phi ps;induction ps as[|p ps ih];intros ks us n hn;[contradiction|].
  unfold Level_substFn;cbn[map Level_subst_go];destruct(Name_eqb p n)eqn:hp.
  - apply Name_eqb_eq in hp;subst p;apply UniverseCompare.eval_subst.
  - apply ih;destruct hn as[hn|hn];[subst p;rewrite Name_eqb_refl in hp;discriminate|exact hn].
Qed.
Theorem plain:forall mode ops env d rcv mi rp rule ctor us ctorUs args margs,
  verifiedChecks mode=true->rr_fire rule=FirePlain->
  IotaExecution.iotaCase3 env rule ctor(fst(IotaExecution.recFireComparands rule(cv_lparams rcv)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops env d rcv mi rp rule ctor us ctorUs args margs=ret true->
  length us=length(cv_lparams rcv)->
  (forall n,In n(cv_lparams ctor)->In n(cv_lparams rcv))->forall phi n,In n(cv_lparams ctor)->
  Level_substFn phi(cv_lparams ctor)ctorUs n=Level_substFn phi(cv_lparams rcv)us n.
Proof.
  intros mode ops env d rcv mi rp rule ctor us ctorUs args margs hm hf hcase hrun hlen hnames phi n hn.
  pose proof(proj1(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hm hcase))as hl.
  unfold IotaExecution.recFireComparands in hl;rewrite hf in hl;cbn[fst]in hl.
  rewrite(mapped phi(cv_lparams ctor)ctorUs _ (UniverseCompare.isEquivList_sound _ _ hl phi)n).
  rewrite substituted by exact hn.
  apply SourceLevelSupport.substitutions_agree;[symmetry;exact hlen|exact(hnames n hn)].
Qed.
End PlainFireUniverse.
Print Assumptions PlainFireUniverse.plain.
