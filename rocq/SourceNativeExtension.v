(** Structural and well-founded native certificates persist through semantic
    extensions that also add projection tables. The proof transports the
    actual typed characteristic equations and certificate statements. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel OpenTyping
  BlockInstall CoreNative CoreReduction CoreLiterals LiteralSound SourceCapabilities
  NatOperationChecks NatOperationGrowth NatEquationContext NatEquationTyping NatEquationInvariant
  NatWfChecks NatWfTyping NatWfStatements NatWfAccepted NatWfInvariant SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNativeExtension.
Import BlockInstallation OpenTyping CoreNative CoreReduction CoreLiterals NatOperationChecks NatEquationContext NatWfChecks.
Section Transport.
Context {V:Type}{ST:SetTheory V}.
Lemma typed:forall env cval next nextval,SourceModelExtension.Holds env cval next nextval->
  forall phi e rho,WellDenoted cval env phi rho e->
  interp nextval next phi rho e=interp cval env phi rho e /\WellDenoted nextval next phi rho e.
Proof. intros;exact(SourceModelExtension.denotation _ _ _ _ H e phi rho H0). Qed.
End Transport.
Module Structural.
Import NatEquationInvariant.
Section Invariant.
Context {V:Type}{ST:SetTheory V}.
Lemma holds_growth : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  SourceModelExtension.Holds env (em_cval m) env' (em_cval m') -> forall phi c,
  Name_mem c natOpNames=true -> natOpGuard env c=true ->
  forallb (natOpStoredOk env) (natOpDeps c)=true -> Holds env (em_cval m) phi c ->
  Holds env' (em_cval m') phi c.
Proof.
  intros env m env' m' hg phi c hc hguard hp he rho hs ab hi.
  pose proof hguard as h; unfold natOpGuard in h; apply andb_true_iff in h as [h _]; apply andb_true_iff in h as [hn _].
  destruct (LiteralSound.nat_guard env hn) as [hNat _].
  destruct (NatEquationContext.sat_members env' m' phi rho hs) as [hy hx].
  pose proof (proj1 (NatEquationContext.nat_grade env m phi hNat rho)) as hwN.
  pose proof (proj1 (typed env (em_cval m) env' (em_cval m') hg phi natTy rho hwN)) as heN.
  rewrite heN in hy,hx.
  pose proof (NatEquationContext.members_sat env m phi hNat rho hy hx) as hs0.
  pose proof (NatEquationTyping.equations env c hc hguard hp) as ht.
  apply Forall_forall with (x:=ab) in ht; [|exact hi]; destruct ht as [t [ha hb]].
  pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ ha rho hs0)) as hwa.
  pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ hb rho hs0)) as hwb.
  rewrite (proj1 (typed env (em_cval m) env' (em_cval m') hg phi (readAt 2 (fst ab)) rho hwa)),
    (proj1 (typed env (em_cval m) env' (em_cval m') hg phi (readAt 2 (snd ab)) rho hwb)).
  exact (he rho hs0 ab hi).
Qed.
Theorem conservative : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  SourceModelExtension.Holds env (em_cval m) env' (em_cval m') ->
  (forall c, Name_mem c natOpNames=true -> natOpStored env' c=true -> natOpStored env c=true) ->
  Certified env (em_cval m) -> Certified env' (em_cval m').
Proof.
  intros env m env' m' hg reflect inv phi c hc hs.
  destruct (inv phi c hc (reflect c hc hs)) as [hguard [hp he]].
  pose proof (SourceModelExtension.lookup env (em_cval m) env' (em_cval m') hg) as hl.
  split; [exact (NatOperationGrowth.guard env env' c hl hguard)|split].
  - exact (NatOperationGrowth.dependencies env env' c hl hp).
  - exact (holds_growth env m env' m' hg phi c hc hguard hp he).
Qed.
End Invariant.
End Structural.
Module WellFounded.
Import NatWfInvariant.
Section Invariant.
Context {V:Type}{ST:SetTheory V}.
Lemma holds_growth : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  SourceModelExtension.Holds env (em_cval m) env' (em_cval m') -> forall phi c,
  Name_mem c natOpWfNames=true -> divModEnvGuard env c=true ->
  Forall (NatWfAccepted.Holds env (em_cval m) phi) (divModCertStmts c) ->
  Forall (NatWfAccepted.Holds env' (em_cval m') phi) (divModCertStmts c).
Proof.
  intros env m env' m' growth phi c hc hg old.
  pose proof hg as h; unfold divModEnvGuard in h; repeat rewrite andb_true_iff in h; destruct h as [[[[h _] _] _] _].
  unfold natOpGuard in h; repeat rewrite andb_true_iff in h; destruct h as [[hn _] _].
  destruct (LiteralSound.nat_guard env hn) as [hNat _].
  apply Forall_forall; intros stmt hin rho hs hhyps.
  destruct (NatEquationContext.sat_members env' m' phi rho hs) as [hy hx].
  pose proof (proj1 (NatEquationContext.nat_grade env m phi hNat rho)) as hwN.
  pose proof (proj1 (typed env (em_cval m) env' (em_cval m') growth phi natTy rho hwN)) as heN.
  rewrite heN in hy,hx; pose proof (NatEquationContext.members_sat env m phi hNat rho hy hx) as hs0.
  pose proof (NatWfStatements.all_typed env 2 gamma c hc hg ltac:(repeat split; reflexivity)) as ht.
  apply Forall_forall with (x:=stmt) in ht; [|exact hin]; destruct ht as [hth hte].
  apply Forall_forall with (x:=stmt) in old; [|exact hin].
  assert (hhyps0 : Forall (fun h=>exists witness, witness ∈ˢ interp (em_cval m) env phi rho (readAt 2 h)) (fst stmt)).
  { apply Forall_forall; intros hyp hi.
    apply Forall_forall with (x:=hyp) in hth; [|exact hi].
    apply Forall_forall with (x:=hyp) in hhyps; [|exact hi]; destruct hhyps as [w hm].
    pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ hth rho hs0)) as hw.
    rewrite (proj1 (typed env (em_cval m) env' (em_cval m') growth phi (readAt 2 hyp) rho hw)) in hm.
    exists w; exact hm. }
  destruct (old rho hs0 hhyps0) as [w hm]; exists w.
  pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ hte rho hs0)) as hw.
  rewrite (proj1 (typed env (em_cval m) env' (em_cval m') growth phi (readAt 2 (snd stmt)) rho hw)); exact hm.
Qed.
Theorem conservative : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  SourceModelExtension.Holds env (em_cval m) env' (em_cval m') ->
  (forall c, Name_mem c natOpWfNames=true -> natOpStored env' c=true -> natOpStored env c=true) ->
  Certified env (em_cval m) -> Certified env' (em_cval m').
Proof.
  intros env m env' m' hg reflect inv phi c hc hs; destruct (inv phi c hc (reflect c hc hs)) as [hguard he].
  split; [apply (guard_growth env env' c (SourceModelExtension.lookup env (em_cval m) env' (em_cval m') hg)); exact hguard|].
  exact (holds_growth env m env' m' hg phi c hc hguard he).
Qed.
End Invariant.
End WellFounded.
End SourceNativeExtension.
Print Assumptions SourceNativeExtension.Structural.conservative.
Print Assumptions SourceNativeExtension.WellFounded.conservative.
