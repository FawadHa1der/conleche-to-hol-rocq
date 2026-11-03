(** Native operand normalization on the exact source dispatcher. Unary
    successor is derived entirely from the literal reading and installed
    signature. Binary arithmetic additionally needs the named operations'
    installed type and ground-result laws. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall
  BlockPositivity OpenTyping OpenSyntaxFacts SourceFrame SourceContext SourceClaims SourceConstants
  SourceReduction SourceArgument SourceLiteral SourceFull SourceDefEq LiteralSound CoreLiterals CoreNative CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNative.
Import BlockInstallation BlockPositivity OpenTyping OpenSyntaxFacts SourceFrame SourceContext CoreLiterals CoreNative CoreReduction.
Lemma raw_shape : forall e n, rawNatLit e=Some n -> e=ELit (LitNat n) \/ (n=0 /\ e=EConst natZeroName []).
Proof.
  intros e n h; destruct e; try discriminate.
  - destruct l; try discriminate; cbn [rawNatLit] in h; destruct (Name_eqb n0 natZeroName) eqn:hn; try discriminate.
    apply Name_eqb_eq in hn; inversion h; subst; auto.
  - destruct l; try discriminate; inversion h; subst; auto.
Qed.
Definition binaryCod c := EConst (if Name_eqb c natBeqName || Name_eqb c natBleName then boolName else natName) [].
Lemma result_closed : forall c a b out, natOpResult c a b=Some out -> hasFvar out=false /\ bvarBound out=0.
Proof.
  intros c a b out h; unfold natOpResult in h.
  repeat match type of h with context [if ?test then _ else _] => destruct test end;
    try discriminate; inversion h; subst; split; reflexivity.
Qed.
Section Native.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Lemma closed_full : forall d e T,
  hasFvar e=false -> hasFvar T=false -> bvarBound T=0 -> Infer env [] e T ->
  SourceClaims.Full env m phi d e T.
Proof.
  intros d e T he hT hb hi hf; split; [apply SourceConstants.closed_frame; assumption|split].
  - intros l h; rewrite (SourceConstants.closed_leaves T hT) in h; contradiction.
  - intros gamma rho hc hs hg; unfold readAt; rewrite !closeN_of_no_fvar by assumption.
    destruct (@Kernel.infer_sound V ST env m phi [] e T hi rho I) as [hwe [hwt [ht hm]]].
    exact (conj hwe (conj (conj hwt ht) hm)).
Qed.
Lemma successor_type : forall d, natLitSupported env=true ->
  SourceClaims.Full env m phi d (EConst natSuccName []) (EForall (EConst natName []) (EConst natName [])).
Proof.
  intros d h; apply closed_full; try reflexivity.
  destruct (LiteralSound.nat_guard env h) as [_ [_ hs]]; apply LiteralSound.infer_mono; [exact hs|reflexivity].
Qed.
Lemma raw_type : forall d e n, natLitSupported env=true -> rawNatLit e=Some n ->
  SourceClaims.Full env m phi d e (EConst natName []).
Proof.
  intros d e n h hr; destruct (raw_shape e n hr) as [->|[-> ->]].
  - apply SourceClaims.full_nat; exact h.
  - apply closed_full; try reflexivity.
    destruct (LiteralSound.nat_guard env h) as [_ [hz _]]; apply LiteralSound.infer_mono; [exact hz|reflexivity].
Qed.
Lemma raw_reduction : forall d e n, natLitSupported env=true -> rawNatLit e=Some n ->
  SourceClaims.Red env m phi d e (ELit (LitNat n)).
Proof.
  intros d e n h hr; destruct (raw_shape e n hr) as [->|[-> ->]]; [apply SourceReduction.refl|].
  apply SourceLiteral.closed_red; try reflexivity; intros gamma rho hs hw hn; split.
  - exact (LiteralSound.nat_supported_wf env h).
  - destruct (LiteralSound.nat_guard env h) as [_ [[ci [hf [hp ht]]] _]].
    cbn [interp interp_natLit]; rewrite hf,hp; reflexivity.
Qed.
Lemma successor_literal : forall d n, natLitSupported env=true ->
  SourceClaims.Red env m phi d (EApp (EConst natSuccName []) (ELit (LitNat n))) (ELit (LitNat (S n))).
Proof.
  intros d n h; apply SourceLiteral.closed_red; try reflexivity; intros gamma rho hs hw hn; split.
  - exact (LiteralSound.nat_supported_wf env h).
  - destruct (LiteralSound.nat_guard env h) as [_ [_ [ci [hf [hp ht]]]]].
    cbn [interp interp_natLit]; rewrite hf,hp; reflexivity.
Qed.
Lemma successor_raw : forall d e n, natLitSupported env=true -> rawNatLit e=Some n ->
  SourceClaims.Red env m phi d (EApp (EConst natSuccName []) e) (ELit (LitNat (S n))).
Proof.
  intros d e n h hr; eapply SourceReduction.trans with (e':=EApp (EConst natSuccName []) (ELit (LitNat n))).
  - apply SourceArgument.reduction with (A:=EConst natName []) (B:=EConst natName []);
      [apply successor_type; exact h|apply SourceClaims.full_nat; exact h|apply raw_reduction; assumption].
  - apply successor_literal; exact h.
Qed.
Variable ops : CheckerOps.
Hypothesis whnf_calls : forall d e e', opWhnf ops env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Theorem unary : forall d c a out,
  reduceNat ops env d (EApp (EConst c []) a)=ret (Some out) ->
  SourceClaims.Red env m phi d (EApp (EConst c []) a) out.
Proof.
  intros d c a out h; unfold reduceNat in h.
  destruct (Name_eqb c natSuccName && natLitSupported env) eqn:hg; [|discriminate].
  apply andb_true_iff in hg as [hc hn]; apply Name_eqb_eq in hc; subst c.
  apply bind_ok in h as [a' [ha h]]; destruct (rawNatLit a') as [n|] eqn:hr; [|discriminate].
  inversion h; subst out; rewrite Nat.add_1_r.
  eapply SourceReduction.trans with (e':=EApp (EConst natSuccName []) a').
  - apply SourceArgument.reduction with (A:=EConst natName []) (B:=EConst natName []);
      [apply successor_type; exact hn|apply raw_type with (n:=n); assumption|apply whnf_calls; exact ha].
  - apply successor_raw; assumption.
Qed.
Hypothesis binary_signature : forall c, Name_mem c binaryNames=true -> natOpStored env c=true ->
  natLitSupported env=true /\ forall d, SourceClaims.Full env m phi d (EConst c [])
    (EForall (EConst natName []) (EForall (EConst natName []) (binaryCod c))).
Hypothesis binary_ground_value : forall c, Name_mem c binaryNames=true -> natOpStored env c=true ->
  forall a b out, natOpResult c a b=Some out -> forall rho,
    WellDenoted (em_cval m) env phi rho out /\
    interp (em_cval m) env phi rho (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b))) =
    interp (em_cval m) env phi rho out.
Lemma partial_type : forall d c n,
  Name_mem c binaryNames=true -> natOpStored env c=true ->
  SourceClaims.Full env m phi d (EApp (EConst c []) (ELit (LitNat n)))
    (EForall (EConst natName []) (binaryCod c)).
Proof.
  intros d c n hc hs; destruct (binary_signature c hc hs) as [hn htype].
  change (SourceClaims.Full env m phi d (EApp (EConst c []) (ELit (LitNat n)))
    (instantiate1 (EForall (EConst natName []) (binaryCod c)) (ELit (LitNat n)) 0)).
  eapply SourceFull.application; [exact (htype d)|apply SourceReduction.refl|apply SourceClaims.full_nat; exact hn|apply SourceDefEq.refl].
Qed.
Lemma binary_ground : forall d c a b out,
  Name_mem c binaryNames=true -> natOpStored env c=true -> natOpResult c a b=Some out ->
  SourceClaims.Red env m phi d (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b))) out.
Proof.
  intros d c a b out hc hs hr; destruct (result_closed c a b out hr) as [hf hb].
  apply SourceLiteral.closed_red; [reflexivity|exact hf|exact hb|].
  intros gamma rho hsat hw hn; exact (binary_ground_value c hc hs a b out hr rho).
Qed.
Theorem binary : forall d c a b out,
  reduceNat ops env d (EApp (EApp (EConst c []) a) b)=ret (Some out) ->
  SourceClaims.Red env m phi d (EApp (EApp (EConst c []) a) b) out.
Proof.
  intros d c a b out h; unfold reduceNat in h.
  destruct (Name_mem c binaryNames && natOpStored env c) eqn:hg.
  - apply andb_true_iff in hg as [hc hs]; destruct (binary_signature c hc hs) as [hn htype].
    apply bind_ok in h as [a' [ha h]]; destruct (rawNatLit a') as [n1|] eqn:hra; [|discriminate].
    apply bind_ok in h as [b' [hb h]]; destruct (rawNatLit b') as [n2|] eqn:hrb; [|discriminate].
    inversion h as [hout].
    assert (har : SourceClaims.Red env m phi d a (ELit (LitNat n1))).
    { eapply SourceReduction.trans; [apply whnf_calls; exact ha|apply raw_reduction; eassumption]. }
    assert (hbr : SourceClaims.Red env m phi d b (ELit (LitNat n2))).
    { eapply SourceReduction.trans; [apply whnf_calls; exact hb|apply raw_reduction; eassumption]. }
    eapply SourceReduction.trans with (e':=EApp (EApp (EConst c []) (ELit (LitNat n1))) b).
    + apply SourceReduction.appFn; apply SourceArgument.reduction with
        (A:=EConst natName []) (B:=EForall (EConst natName []) (binaryCod c));
        [exact (htype d)|apply SourceClaims.full_nat; exact hn|exact har].
    + eapply SourceReduction.trans with (e':=EApp (EApp (EConst c []) (ELit (LitNat n1))) (ELit (LitNat n2))).
      * apply SourceArgument.reduction with (A:=EConst natName []) (B:=binaryCod c);
          [apply partial_type; assumption|apply SourceClaims.full_nat; exact hn|exact hbr].
      * apply binary_ground; assumption.
  - destruct (Name_mem c natOpWfNames && natLitSupported env); [|discriminate].
    apply bind_ok in h as [a' [ha h]]; destruct (rawNatLit a'); [|discriminate].
    apply bind_ok in h as [b' [hb h]]; destruct (rawNatLit b'); discriminate.
Qed.
Theorem body : forall d e out, reduceNat ops env d e=ret (Some out) -> SourceClaims.Red env m phi d e out.
Proof.
  intros d e out h; destruct e as [i|i ty|u|c us|f a|A b|A B|A v b|lit|sn i e]; try discriminate.
  destruct f as [j|j ty|u|c us|g b|A body|A B|A v body|lit|sn j sub]; try discriminate.
  - destruct us; [eapply unary; exact h|discriminate].
  - destruct g as [j|j ty|u|c us|g x|A body|A B|A v body|lit|sn j sub]; try discriminate.
    destruct us; [eapply binary; exact h|discriminate].
Qed.
End Native.
End SourceNative.
Print Assumptions SourceNative.unary.
Print Assumptions SourceNative.body.
