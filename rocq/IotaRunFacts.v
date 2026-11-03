(** Exact successful-run evidence for the source iota body. These facts
    expose the level/parameter/telescope/index certificate runs where case 3
    requires them. They neither assume an iota equation nor certify a callback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockInstall IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module IotaRunFacts.
Import BlockInstallation IotaExecution.
Definition Case3Checks ops env depth cv mI rP rl cvj us usj args margs :=
  let cmp := recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP in
  UniverseCompare.isEquivList usj (fst cmp) = Some true /\
  defEqList ops env depth (firstn (rr_ctorParams rl) margs) (snd cmp) = ret true /\
  iotaCertsFull ops env depth (instantiateLevels (cv_lparams cvj) usj (cv_type cvj)) margs = ret true /\
  iotaIndexOk ops env depth mI rP (rr_ctorParams rl)
    (instantiateLevels (cv_lparams cvj) usj (cv_type cvj)) margs (skipn rP (firstn mI args)) = ret true.
Theorem fireCheck_success : forall mode ops env depth cv mI rP rl cvj us usj args margs,
  fireCheck mode ops env depth cv mI rP rl cvj us usj args margs = ret true ->
  verifiedChecks mode = true ->
  iotaCase3 env rl cvj (fst (recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP)) = true ->
  Case3Checks ops env depth cv mI rP rl cvj us usj args margs.
Proof.
  intros mode ops env depth cv mI rP rl cvj us usj args margs h hm h3.
  unfold fireCheck in h; rewrite hm,h3 in h; cbn [andb] in h.
  apply bind_ok in h as [lok [hl h]]; destruct lok; [|discriminate].
  apply bind_ok in h as [pok [hp h]]; destruct pok; [|discriminate].
  apply bind_ok in h as [cok [hc hi]]; destruct cok; [|discriminate].
  unfold Case3Checks; repeat split; try assumption.
  unfold liftFueled,unwrap in hl.
  destruct (UniverseCompare.isEquivList usj
    (fst (recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP))) as [b|];
    inversion hl; reflexivity.
Qed.
Theorem prepared_success : forall mode ops env depth cv mI rP rules us args major reduct,
  iotaPrepared mode ops env depth cv mI rP rules us args major = ret (Some reduct) ->
  exists cj usj cvj cnP cnF rl,
    getAppFn major = EConst cj usj /\ Env_find env cj = Some (CICtor cvj cnP cnF) /\
    find (fun r => Name_eqb (rr_ctor r) cj) rules = Some rl /\
    length (getAppArgs major) = rr_ctorParams rl + rr_nfields rl /\
    fireCheck mode ops env depth cv mI rP rl cvj us usj args (getAppArgs major) = ret true /\
    reduct = mkAppN (instantiateLevels (cv_lparams cv) us (rr_rhs rl))
      (firstn rP args ++ skipn (rr_ctorParams rl) (getAppArgs major)).
Proof.
  intros mode ops env depth cv mI rP rules us args major reduct h.
  unfold iotaPrepared in h.
  destruct (getAppFn major) as [i|i ty|u|cj usj|f a|A b|A B|T v b|l|T i e] eqn:hh; try discriminate.
  destruct (Env_find env cj) as [ci|] eqn:hfind; [|discriminate].
  destruct ci as [cv'|cv' v hint|cv'|cv' caps|cvj cnP cnF|cv' mi rp rs]; try discriminate.
  destruct (find (fun r => Name_eqb (rr_ctor r) cj) rules) as [rl|] eqn:hr; [|discriminate].
  destruct (length (getAppArgs major) =? rr_ctorParams rl+rr_nfields rl) eqn:hlen; [|discriminate].
  apply Nat.eqb_eq in hlen; apply bind_ok in h as [ok [hf h]]; destruct ok; [|discriminate].
  inversion h; subst reduct; exists cj,usj,cvj,cnP,cnF,rl; repeat split; assumption || reflexivity.
Qed.
Theorem iota_success : forall mode ops prepare env depth e reduct,
  iotaRec mode ops prepare env depth e = ret (Some reduct) ->
  exists c us cv mI rP rules major,
    getAppFn e = EConst c us /\ Env_find env c = Some (CIRec cv mI rP rules) /\
    length (getAppArgs e) = mI+1 /\ length us = length (cv_lparams cv) /\
    isSome (peelPis (mI+1) (cv_type cv)) = true /\
    prepare env depth c rules (nth mI (getAppArgs e) (EBVar 0)) = ret major /\
    iotaPrepared mode ops env depth cv mI rP rules us (getAppArgs e) major = ret (Some reduct).
Proof.
  intros mode ops prepare env depth e reduct h; unfold iotaRec in h.
  destruct (getAppFn e) as [i|i ty|u|c us|f a|A b|A B|T v b|l|T i e'] eqn:hh; try discriminate.
  destruct (Env_find env c) as [ci|] eqn:hfind; [|discriminate].
  destruct ci as [cv|cv v hint|cv|cv caps|cv np nf|cv mI rP rules]; try discriminate.
  destruct ((length (getAppArgs e) =? mI+1) && (length us =? length (cv_lparams cv)) &&
    isSome (peelPis (mI+1) (cv_type cv))) eqn:hg; [|discriminate].
  apply andb_true_iff in hg as [hg ht]; apply andb_true_iff in hg as [ha hu].
  apply Nat.eqb_eq in ha,hu; apply bind_ok in h as [major [hp hf]].
  exists c,us,cv,mI,rP,rules,major; repeat split; assumption || reflexivity.
Qed.
Theorem selected_rule_stored : forall rules cj rl,
  find (fun r => Name_eqb (rr_ctor r) cj) rules = Some rl -> In rl rules /\ rr_ctor rl = cj.
Proof.
  intros; apply find_some in H as [hin he]; split; [exact hin|now apply Name_eqb_eq].
Qed.
End IotaRunFacts.
Print Assumptions IotaRunFacts.iota_success.
Print Assumptions IotaRunFacts.fireCheck_success.
