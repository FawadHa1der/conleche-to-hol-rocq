(** Compose the actual source definitional-equality body. The still separate
    native, offset, structure/unit and fast-proof certificates are explicit
    obligations; all dispatcher control and recursive callback uses are
    proved, including the second projection-normalization attempt. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics
  BlockInstall CoreLiterals CoreNative CoreReduction CoreCertificates CoreDefEq
  SourceClaims SourceReduction SourceDefEq SourceQuick SourceEta SourceConstants
  SourceWhnf SourceDelta SourceStuck.
Unset Implicit Arguments.
Module SourceCompare.
Import BlockInstallation CoreLiterals CoreReduction CoreCertificates CoreDefEq.
Local Opaque defeqLoopFuel.
Lemma bool_true : forall e, isBoolTrue e=true -> e=EConst CoreNative.boolTrueName nil.
Proof.
  intros e h; destruct e; try discriminate; destruct l; try discriminate.
  cbn [isBoolTrue] in h; apply Name_eqb_eq in h; subst; reflexivity.
Qed.
Section Body.
Context {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (mode : CheckMode) (r : Calls).
Hypothesis verified : verifiedChecks mode=true.
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some (CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Hypothesis defeq_calls : forall d a b, defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis infer_calls : forall d e T, infer r env d e=ret T -> SourceClaims.Full env m phi d e T.
Hypothesis io_calls : forall d e T, inferIO r env d e=ret T -> SourceClaims.IO env m phi d e T.
Hypothesis core_calls : forall cheap d e e', whnfCore r cheap env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Hypothesis whnf_calls : forall d e e', whnf r env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Hypothesis offset_steps : forall d a b, defeqOffset r env d a b=ret (Some true) -> SourceClaims.DefEq env m phi d a b.
Hypothesis native_steps : forall d e e', CoreNative.reduceNat (checkerOps r) env d e=ret (Some e') -> SourceClaims.Red env m phi d e e'.
Hypothesis projection_steps : forall d sn i e e', reduceProjCore mode r env d sn i e=ret (Some e') -> SourceClaims.Red env m phi d (EProj sn i e) e'.
Hypothesis prop_certificate : forall d a b, propIrrel r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis stuck_certificate : forall d a b, stuckIrrel r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Lemma shortcut : forall d a, boolTrueShortcut r env d a=ret true ->
  SourceClaims.Red env m phi d a (EConst CoreNative.boolTrueName nil).
Proof.
  intros d a h; unfold boolTrueShortcut in h; apply bind_ok in h as [b [hb h]].
  inversion h as [ht]; apply bool_true in ht; subst b; apply whnf_calls; exact hb.
Qed.
Theorem body : forall d a b, defeqBody mode r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; unfold defeqBody in h; destruct (eqExpr a b) eqn:he.
  { apply eqExpr_true in he; subst; apply SourceDefEq.refl. }
  apply bind_ok in h as [bt [hbt h]]; destruct bt.
  { destruct (isBoolTrue b && (eager mode || negb (hasFvar a))) eqn:hc; [|discriminate].
    apply andb_true_iff in hc as [hb _]; apply bool_true in hb; subst b.
    apply SourceDefEq.redL with (a':=EConst CoreNative.boolTrueName nil); [apply shortcut; exact hbt|apply SourceDefEq.refl]. }
  apply bind_ok in h as [q [hq h]]; destruct q as [v|].
  { inversion h; subst v; eapply SourceQuick.quick; eauto. }
  apply bind_ok in h as [pi [hpi h]]; destruct pi; [apply prop_certificate; exact hpi|].
  apply bind_ok in h as [a' [ha h]]; apply bind_ok in h as [b' [hb h]].
  apply SourceDefEq.redL with (a':=a'); [apply core_calls with (cheap:=true); exact ha|].
  apply SourceDefEq.redR with (b':=b'); [apply core_calls with (cheap:=true); exact hb|].
  apply bind_ok in h as [q [hq' h]]; destruct q as [v|].
  { inversion h; subst v; eapply SourceQuick.quick; eauto. }
  apply bind_ok in h as [lazy [hlazy h]].
  pose proof (SourceDelta.loop env m phi mode r verified definition_scope defeq_calls infer_calls core_calls
    offset_steps native_steps defeqLoopFuel d a' b' lazy hlazy) as hsem.
  destruct lazy as [v|a1 b1].
  { inversion h; subst v; exact hsem. }
  destruct hsem as [ha1 hb1].
  apply SourceDefEq.redL with (a':=a1); [exact ha1|].
  apply SourceDefEq.redR with (b':=b1); [exact hb1|].
  apply bind_ok in h as [pp [hpp h]]; destruct pp.
  { eapply SourceDelta.projection_pair; eauto. }
  destruct (negb (headIsProj a1) && negb (headIsProj b1)).
  { eapply SourceStuck.body; eauto. }
  apply bind_ok in h as [a2 [ha2 h]]; apply bind_ok in h as [b2 [hb2 h]].
  destruct (eqExpr a2 a1 && eqExpr b2 b1).
  - eapply SourceStuck.body; eauto.
  - apply SourceDefEq.redL with (a':=a2); [apply core_calls with (cheap:=false); exact ha2|].
    apply SourceDefEq.redR with (b':=b2); [apply core_calls with (cheap:=false); exact hb2|apply defeq_calls; exact h].
Qed.
End Body.
End SourceCompare.
Print Assumptions SourceCompare.body.
