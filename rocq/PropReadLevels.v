(** Universe substitution for the wrapper-backed peeled-sort reader and
    exact interpretation of substituted PropWhen metadata. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockInstall PropRead PropReadInstantiation.
Import ListNotations.
Unset Implicit Arguments.
Module PropReadLevels.
Import BlockInstallation PropRead PropReadInstantiation UniverseCompare.
Lemma head : forall e ps us,
  getAppFn(instantiateLevels ps us e)=instantiateLevels ps us (getAppFn e).
Proof. induction e; intros; cbn [instantiateLevels getAppFn]; try reflexivity; exact (IHe1 ps us). Qed.
Lemma args : forall e ps us,
  getAppArgs(instantiateLevels ps us e)=map (instantiateLevels ps us) (getAppArgs e).
Proof. induction e; intros; cbn [instantiateLevels getAppArgs]; try reflexivity; rewrite IHe1,map_app; reflexivity. Qed.
Theorem unwrap : forall env fuel e ps us,
  unwrapIdDefs env fuel (instantiateLevels ps us e)=instantiateLevels ps us (unwrapIdDefs env fuel e).
Proof.
  intros env fuel; induction fuel as [|fuel ih]; intros e ps us; [reflexivity|].
  cbn [unwrapIdDefs]; rewrite head,args,length_map.
  destruct(getAppFn e); cbn [instantiateLevels]; try reflexivity.
  destruct(Env_find env n) as [ci|]; [|reflexivity].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv maj pre rules]; try reflexivity.
  destruct(lamProj 0 value) as [[k j]|]; [|reflexivity].
  destruct((k <=? length(getAppArgs e)) && (length(getAppArgs e)=?k)); [|reflexivity].
  rewrite (map_nth (instantiateLevels ps us) (getAppArgs e) e (k-1-j)); apply ih.
Qed.
Theorem peel : forall env n e ps us,
  peelPisW env n (instantiateLevels ps us e)=option_map (instantiateLevels ps us) (peelPisW env n e).
Proof.
  intros env n; induction n as [|n ih]; intros e ps us.
  - change (Some(unwrapIdDefs env 4 (instantiateLevels ps us e))=Some(instantiateLevels ps us (unwrapIdDefs env 4 e))).
    rewrite unwrap; reflexivity.
  - rewrite !peel_succ,unwrap; destruct(unwrapIdDefs env 4 e); cbn [instantiateLevels]; try reflexivity; apply ih.
Qed.
Theorem peeled_sort : forall env n e ps us u,
  peelPisW env n e=Some(ESort u) ->
  peelPisW env n (instantiateLevels ps us e)=Some(ESort (subst ps us u)).
Proof. intros; rewrite peel,H; reflexivity. Qed.
Theorem substituted_holds : forall phi ps us pw,
  holds phi (substPW ps us pw)=holds (substFn phi ps us) pw.
Proof.
  intros phi ps us [|ns]; [reflexivity|].
  unfold substPW,bindZ; rewrite bindGo_holds.
  induction ns as [|n ns ih]; [reflexivity|].
  cbn [forallb holds]; rewrite zeronessOf_holds; f_equal; exact ih.
Qed.
Theorem zero_after_substitution : forall phi ps us u,
  holds phi (substPW ps us (zeronessOf u))=true -> Level_eval phi (subst ps us u)=0.
Proof. intros; rewrite substituted_holds,zeronessOf_holds in H; apply Nat.eqb_eq in H; rewrite eval_subst; exact H. Qed.
End PropReadLevels.
Print Assumptions PropReadLevels.peeled_sort.
Print Assumptions PropReadLevels.substituted_holds.
