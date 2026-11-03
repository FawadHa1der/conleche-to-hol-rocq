(** Exact accepted-run evidence for WF Nat pin variants: every proof is
    paired with a statement; success identifies a guarded attempted variant.
    A thrown checker error is propagated rather than treated as mismatch. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax Semantics BlockInstall CoreNative
  NatOperationChecks NatWfChecks.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfRunFacts.
Import BlockInstallation CoreNative NatOperationChecks NatWfChecks.
Definition CertChecked ops env c value stmt proof :=
  divModCertGuard env c value (fst stmt) (snd stmt) proof=true /\
  exists T, opInfer ops env 4 (divModCertApplied (substConstAll c value proof) (map (substConst0 c value) (fst stmt)))=ret T /\
    opDefEq ops env 4 T (substConst0 c value (snd stmt))=ret true.
Theorem certificates : forall ops env c value stmts proofs,
  checkDivModCerts ops env c value stmts proofs=ret true ->
  Forall2 (CertChecked ops env c value) stmts proofs.
Proof.
  intros ops env c value stmts; induction stmts as [|[hyps eqE]rest ih]; intros [|proof proofs] h; try discriminate; [constructor|].
  cbn [checkDivModCerts] in h; destruct (divModCertGuard env c value hyps eqE proof) eqn:hg; [|discriminate].
  apply bind_ok in h as [T [hi h]]; apply bind_ok in h as [ok [he h]]; destruct ok; [|discriminate].
  constructor; [split; [exact hg|exists T; auto]|apply ih; exact h].
Qed.
Theorem type_pins : forall ops env pins, checkTypePins ops env pins=ret true ->
  Forall (fun p=>opDefEq ops env 0 (typePinStored env (fst p)) (snd p)=ret true) pins.
Proof.
  intros ops env pins; induction pins as [|[n ty]rest ih]; intro h; [constructor|].
  cbn [checkTypePins] in h; apply bind_ok in h as [ok [he h]]; destruct ok; [|discriminate].
  constructor; [exact he|apply ih; exact h].
Qed.
Theorem attempt : forall ops env c value ps, checkDivModPinAt ops env c value ps=ret true ->
  Forall (fun p=>opDefEq ops env 0 (typePinStored env (fst p)) (snd p)=ret true) (divModTypePins ps c) /\
  opDefEq ops env 0 value (divModDeclPin ps c)=ret true /\
  Forall2 (CertChecked ops env c value) (divModCertStmts c) (divModCertProofs ps c).
Proof.
  intros ops env c value ps h; unfold checkDivModPinAt in h.
  apply bind_ok in h as [okTypes [ht h]]; destruct okTypes; [|discriminate].
  apply bind_ok in h as [okPin [hp h]]; destruct okPin; [|discriminate].
  split; [apply type_pins; exact ht|split; [exact hp|apply certificates; exact h]].
Qed.
Theorem variant : forall ops env c value pins, checkDivModPinLoop ops env c value pins=ret tt ->
  exists ps, In ps pins /\ divModPinGuard ps env c=true /\
    divModCertsGuard ps env c value=true /\ checkDivModPinAt ops env c value ps=ret true.
Proof.
  intros ops env c value pins; induction pins as [|ps rest ih]; intro h; [discriminate|].
  cbn [checkDivModPinLoop] in h; destruct (divModPinGuard ps env c && divModCertsGuard ps env c value) eqn:hg.
  - apply bind_ok in h as [ok [ha h]]; destruct ok.
    + apply andb_true_iff in hg as [hp hc]; exists ps; split; [left; reflexivity|exact (conj hp (conj hc ha))].
    + destruct (ih h) as [ps' [hi hh]]; exists ps'; split; [right; exact hi|exact hh].
  - destruct (ih h) as [ps' [hi hh]]; exists ps'; split; [right; exact hi|exact hh].
Qed.
Theorem checked : forall ops pins env env2 c, checkDivModPin ops pins env env2 c=ret tt ->
  divModEnvGuard env2 c=true /\ exists cv value hint ps,
    Env_find env2 c=Some (CIDefn cv value hint) /\ In ps pins /\
    divModPinGuard ps env c=true /\ divModCertsGuard ps env c value=true /\
    Forall (fun p=>opDefEq ops env 0 (typePinStored env (fst p)) (snd p)=ret true) (divModTypePins ps c) /\
    opDefEq ops env 0 value (divModDeclPin ps c)=ret true /\
    Forall2 (CertChecked ops env c value) (divModCertStmts c) (divModCertProofs ps c).
Proof.
  intros ops pins env env2 c h; unfold checkDivModPin in h.
  destruct (divModEnvGuard env2 c) eqn:hg; [|discriminate]; split; [reflexivity|].
  destruct (Env_find env2 c) as [ci|] eqn:hf; [|discriminate].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv major prefix rules]; try discriminate.
  destruct (variant ops env c value pins h) as [ps [hi [hp [hc ha]]]].
  exists cv,value,hint,ps; split; [reflexivity|split; [exact hi|split; [exact hp|split; [exact hc|]]]].
  exact (attempt ops env c value ps ha).
Qed.
Lemma self_dependency : forall c, Name_mem c natOpWfNames=true -> In c (natOpDeps c).
Proof.
  intros c hc; unfold natOpWfNames,natDivModNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; vm_compute; intuition.
Qed.
Theorem native_pins : forall ops pins env env2 c,
  Name_mem c natOpWfNames=true -> checkDivModPin ops pins env env2 c=ret tt ->
  natOpGuard env2 c=true /\ natOpStoredOk env2 c=true.
Proof.
  intros ops pins env env2 c hc h; pose proof (proj1 (checked ops pins env env2 c h)) as hg.
  unfold divModEnvGuard in hg; apply andb_true_iff in hg as [hg _]; apply andb_true_iff in hg as [hg _];
    apply andb_true_iff in hg as [hg _]; apply andb_true_iff in hg as [hn hp].
  split; [exact hn|apply forallb_forall with (x:=c) in hp; [exact hp|apply self_dependency; exact hc]].
Qed.
Theorem attempt_error_propagated : forall ops env c value ps rest err,
  divModPinGuard ps env c=true -> divModCertsGuard ps env c value=true ->
  checkDivModPinAt ops env c value ps=inl err ->
  checkDivModPinLoop ops env c value (ps::rest)=inl err.
Proof. intros; cbn [checkDivModPinLoop]; rewrite H,H0,H1; reflexivity. Qed.
Example empty_variants_decline : forall ops env c value,
  checkDivModPinLoop ops env c value []=fail Unsupported NativeNatUnsupported.
Proof. reflexivity. Qed.
Example proof_count_mismatch : forall ops env c value stmt rest,
  checkDivModCerts ops env c value (stmt::rest) []=ret false.
Proof. intros; destruct stmt; reflexivity. Qed.
End NatWfRunFacts.
Print Assumptions NatWfRunFacts.checked.
Print Assumptions NatWfRunFacts.native_pins.
