(** The infer-only Pi branch.  Its domain/body calls remain infer-only.
    Existing grading makes their values types, and syntactic Pi rigidity
    excludes the hereditary alternative when the inferred type reduces to a
    sort.  No full-inference callback is substituted for those source calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  IOGrade SourceClaims SourceIO SourceReduction CoreKnot CoreRigid CoreReduction CoreInference.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIOPi.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Inference.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Lemma type_in_sort : forall d e s u gamma rho,
  SourceClaims.IO env m phi d e s -> SourceClaims.Red env m phi d s (ESort u) ->
  (forall A B, s=EForall A B -> ESort u=s) ->
  Frame d e -> CtxOkS cv env phi d gamma e -> Sat cv env phi gamma rho ->
  LeavesGr cv env phi d e rho -> GradedTy cv env phi rho (readAt d e) ->
  interp cv env phi rho (readAt d e) ∈ˢ typeU (Level_eval phi u).
Proof.
  intros d e s u gamma rho hi hr rigid hf hc hs hg [hw hT].
  destruct (hi hf) as [hfs [hsub hsem]].
  pose proof (ctx_sub cv env phi d gamma e s hsub hc) as hcs.
  pose proof (leaves_gr_sub cv env phi d e s rho hsub hg) as hgs.
  pose proof (SourceIO.rel_red env m phi d s (ESort u) gamma rho _ hr hfs rigid hcs hs hgs
    (proj1 (hsem gamma rho hc hs hg hw))) as hrel.
  destruct hrel as [hp|[hm|hh]].
  - exfalso; exact (IsTy_ne_pt hT hp).
  - exact (proj2 (proj2 hm)).
  - exact (False_rect _ hh).
Qed.
Theorem pi : forall d A body s t u v,
  SourceClaims.IO env m phi d A s -> SourceClaims.Red env m phi d s (ESort u) ->
  (forall X Y, s=EForall X Y -> ESort u=s) ->
  SourceClaims.IO env m phi (S d) (instantiate1 body (EFVar d A) 0) t ->
  SourceClaims.Red env m phi (S d) t (ESort v) ->
  (forall X Y, t=EForall X Y -> ESort v=t) ->
  SourceClaims.IO env m phi d (EForall A body) (ESort (LIMax u v)).
Proof.
  intros d A body s t u v hiA hrA rigidA hib hrb rigidb hf.
  destruct (proj1 (SourceReduction.frame_pi d A body) hf) as [hfA [hwb [hbb hlb]]].
  pose proof (frame_open d A body hfA hwb hbb hlb) as hfop.
  assert (hsubA : LeavesSub A (EForall A body)) by (intros l h; apply in_app_iff; auto).
  assert (hsubb : LeavesSub body (EForall A body)) by (intros l h; apply in_app_iff; auto).
  split; [split; [reflexivity|split; [reflexivity|intros l h; contradiction]]|].
  split; [intros l h; contradiction|intros gamma rho hc hs hg hw].
  destruct (proj1 (ctx_pi cv env phi d gamma A body) hc) as [hcA hcb].
  pose proof (leaves_gr_sub cv env phi d (EForall A body) A rho hsubA hg) as hgA.
  pose proof (leaves_gr_sub cv env phi d (EForall A body) body rho hsubb hg) as hgb.
  destruct hw as [hwA [hTA [hwBody hTBody]]].
  assert (hgrA : GradedTy cv env phi rho (readAt d A)) by (split; assumption).
  pose proof (type_in_sort d A s u gamma rho hiA hrA rigidA hfA hcA hs hgA hgrA) as hmA.
  pose proof (ctx_open cv env phi d gamma A body hcA hcb hfA hlb) as hcop.
  assert (hopen : readAt (S d) (instantiate1 body (EFVar d A) 0)=closeN d 1 body).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwb|exact hbb]. }
  assert (hbody : forall x, x ∈ˢ interp cv env phi rho (readAt d A) ->
    interp cv env phi (push x rho) (closeN d 1 body) ∈ˢ typeU (Level_eval phi v)).
  { intros x hx; rewrite <-hopen.
    apply (type_in_sort (S d) (instantiate1 body (EFVar d A) 0) t v
      (readAt d A::gamma) (push x rho) hib hrb rigidb hfop hcop).
    - apply (proj2 (@Sat_cons V ST cv env phi (readAt d A) gamma x rho)); auto.
    - exact (leaves_gr_open cv env phi d gamma A body rho x hcA hcb hfA hlb hgA hgb hgrA).
    - rewrite hopen; split; [exact (hwBody x hx)|exact (hTBody x hx)]. }
  apply IOGrade.open_of_mem; split; [exact I|split; [apply IsTy_typeU|]].
  apply piV_mem_typeU; [exact hmA|exact hbody].
Qed.
Theorem pi_core : forall mode fuel d A body s t u v,
  CoreReduction.inferIO (CoreKnot.pureKnot mode fuel) env d A=ret s ->
  CoreReduction.whnf (CoreKnot.pureKnot mode fuel) env d s=ret (ESort u) ->
  CoreReduction.inferIO (CoreKnot.pureKnot mode fuel) env (S d) (instantiate1 body (EFVar d A) 0)=ret t ->
  CoreReduction.whnf (CoreKnot.pureKnot mode fuel) env (S d) t=ret (ESort v) ->
  SourceClaims.IO env m phi d A s -> SourceClaims.Red env m phi d s (ESort u) ->
  SourceClaims.IO env m phi (S d) (instantiate1 body (EFVar d A) 0) t ->
  SourceClaims.Red env m phi (S d) t (ESort v) ->
  CoreReduction.inferIO (CoreKnot.pureKnot mode (S fuel)) env d (EForall A body)=ret (ESort (LIMax u v)) /\
  SourceClaims.IO env m phi d (EForall A body) (ESort (LIMax u v)).
Proof.
  intros mode fuel d A body s t u v hA hu hb hv hiA hrA hib hrb; split.
  - rewrite CoreKnot.hereditary_io_slot; unfold CoreInference.inferBodyIO,CoreInference.body.
    cbn [CoreReduction.ioView CoreReduction.infer]; rewrite hA; cbn [bind ret].
    unfold CoreReduction.ensureSort; cbn [CoreReduction.ioView CoreReduction.whnf].
    rewrite hu; cbn [bind ret]; rewrite hb; cbn [bind ret]; rewrite hv; reflexivity.
  - eapply pi; [exact hiA|exact hrA| |exact hib|exact hrb|].
    + intros X Y he; rewrite he in hu |- *; exact (CoreRigid.whnf_forall mode fuel env d X Y (ESort u) hu).
    + intros X Y he; rewrite he in hv |- *; exact (CoreRigid.whnf_forall mode fuel env (S d) X Y (ESort v) hv).
Qed.
End Inference.
End SourceIOPi.
Print Assumptions SourceIOPi.type_in_sort.
Print Assumptions SourceIOPi.pi_core.
