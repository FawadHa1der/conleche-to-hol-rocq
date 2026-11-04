(** Full and infer-only source inference commute with fresh-level renaming.
    The actual stored declaration and projection-body closure invariants are
    explicit; recursive calls use the six-slot bisimulation hypothesis. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation CoreReduction CoreInference
  SourceScopes SourceFrame SourceReduction SourceShift SourceShiftCalls SourceShiftInferenceGuards.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftInference.
Import BlockInstallation BlockPositivity SourceFrame SourceShift SourceShiftCalls.
Lemma bind_unchanged:forall A B B'(g:B->B')(x:Result A)(k:A->Result B)(k':A->Result B'),
  (forall a,x=ret a ->k' a=mapResult g(k a)) ->bind x k'=mapResult g(bind x k).
Proof. intros A B B' g[err|a]k k' h;[reflexivity|apply h;reflexivity]. Qed.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis projections:SourceShiftInferenceGuards.ProjectionBodies env.
Lemma infer_sort:forall p d A,p<=d ->Frame d A ->
  bind(CoreReduction.infer r env(S d)(shift p A))(CoreReduction.ensureSort r env(S d))=
  bind(CoreReduction.infer r env d A)(CoreReduction.ensureSort r env d).
Proof.
  intros p d A hpd hA;eapply bind_same;[apply full_shift;[exact shifts|exact hpd|exact hA]|intros t ht].
  apply SourceShiftInferenceGuards.sort;[exact shifts|exact hpd|exact(full_frames env r frames d A t hA ht)].
Qed.
Lemma domain_check:forall p d A,p<=d ->Frame d A ->
  (t<-CoreReduction.infer r env(S d)(shift p A);;CoreReduction.ensureSort r env(S d)t;;ret tt)=
  (t<-CoreReduction.infer r env d A;;CoreReduction.ensureSort r env d t;;ret tt).
Proof.
  intros;eapply bind_same;[apply full_shift;[exact shifts|exact H|exact H0]|intros t ht].
  rewrite(SourceShiftInferenceGuards.sort env r shifts p d t H(full_frames env r frames d A t H0 ht));reflexivity.
Qed.
Lemma arg_check:forall p d a ty,p<=d ->Frame d a ->Frame d ty ->
  (ta<-CoreReduction.infer r env(S d)(shift p a);;
    eq<-CoreInference.defeqArg r env(S d)(shift p a)ta(shift p ty);;guard eq Invalid ParameterMismatch)=
  (ta<-CoreReduction.infer r env d a;;eq<-CoreInference.defeqArg r env d a ta ty;;guard eq Invalid ParameterMismatch).
Proof.
  intros;eapply bind_same;[apply full_shift;[exact shifts|exact H|exact H0]|intros ta hta].
  rewrite(SourceShiftInferenceGuards.argument env r shifts p d a ta ty H(full_frames env r frames d a ta H0 hta)H1);reflexivity.
Qed.
Lemma let_check:forall p d ty value,p<=d ->Frame d ty ->Frame d value ->
  (ttyp<-CoreReduction.infer r env(S d)(shift p ty);;CoreReduction.ensureSort r env(S d)ttyp;;
    tv<-CoreReduction.infer r env(S d)(shift p value);;eq<-CoreReduction.defeq r env(S d)tv(shift p ty);;guard eq Invalid ParameterMismatch)=
  (ttyp<-CoreReduction.infer r env d ty;;CoreReduction.ensureSort r env d ttyp;;
    tv<-CoreReduction.infer r env d value;;eq<-CoreReduction.defeq r env d tv ty;;guard eq Invalid ParameterMismatch).
Proof.
  intros p d ty value hpd hty hv;eapply bind_same;[apply full_shift;[exact shifts|exact hpd|exact hty]|intros tty htty].
  rewrite(SourceShiftInferenceGuards.sort env r shifts p d tty hpd(full_frames env r frames d ty tty hty htty)).
  apply bind_equal;intros u hu;eapply bind_same;[apply full_shift;[exact shifts|exact hpd|exact hv]|intros tv htv].
  rewrite(equal_shift env r shifts p d tv ty hpd(full_frames env r frames d value tv hv htv)hty);reflexivity.
Qed.
Theorem body:forall full p d e,p<=d ->Frame d e ->
  CoreInference.body full r env(S d)(shift p e)=mapResult(shift p)(CoreInference.body full r env d e).
Proof.
  intros full p d e hpd he;destruct e;cbn[shift CoreInference.body].
  - reflexivity.
  - destruct he as[hw[hb hl]];cbn[WScoped MajorPreparation.wscopedB]in hw;apply andb_true_iff in hw as[hi ht].
    apply Nat.ltb_lt in hi;assert(hn:(n<?d)=true)by(apply Nat.ltb_lt;exact hi);rewrite hn.
    destruct(p<=?n)eqn:hp;cbn[CoreInference.body].
    + assert(hn':(S n<?S d)=true)by(apply Nat.ltb_lt;lia);rewrite hn';reflexivity.
    + assert(hn':(n<?S d)=true)by(apply Nat.ltb_lt;lia);rewrite hn';cbn[mapResult ret];f_equal;symmetry.
      apply SourceShift.self;apply Nat.leb_gt in hp;pose proof(wscoped_range e n ht);lia.
  - reflexivity.
  - destruct(Env_find env n)as[ci|]eqn:hfind;[|reflexivity].
    unfold guard;destruct(length l=?length(cv_lparams(toConstantVal ci)));[|reflexivity].
    cbn[bind ret mapResult];f_equal;rewrite SourceShift.levels.
    destruct(SourceScopes.declaration_scope env scopes n ci hfind)as[_[hc _]].
    rewrite(SourceShift.closed_self(cv_type(toConstantVal ci))p hc);reflexivity.
  - apply SourceReduction.frame_app in he as[hf ha].
    eapply bind_map;[apply full_shift;[exact shifts|exact hpd|exact hf]|intros tf htf].
    pose proof(full_frames env r frames d e1 tf hf htf)as hftf.
    eapply bind_map;[apply normal_shift;[exact shifts|exact hpd|exact hftf]|intros w hw].
    pose proof(normal_frames env r frames d tf w hftf hw)as hfw.
    destruct w;cbn[shift];try reflexivity.
    + destruct(p<=?n);reflexivity.
    + apply SourceReduction.frame_pi in hfw as[hA[hB[hbound hleaves]]].
      assert(hcheck:(if full then
        ta<-CoreReduction.infer r env(S d)(shift p e2);;
        eq<-CoreInference.defeqArg r env(S d)(shift p e2)ta(shift p w1);;guard eq Invalid ParameterMismatch else ret tt)=
        (if full then ta<-CoreReduction.infer r env d e2;;eq<-CoreInference.defeqArg r env d e2 ta w1;;guard eq Invalid ParameterMismatch else ret tt)).
      { destruct full;[apply arg_check;assumption|reflexivity]. }
      rewrite hcheck;apply bind_unchanged;intros u hu;cbn[mapResult ret];f_equal;symmetry;apply SourceShift.instantiate.
  - apply SourceReduction.frame_lam in he as[hA[hB[hbound hleaves]]].
    assert(hcheck:(if full then t<-CoreReduction.infer r env(S d)(shift p e1);;CoreReduction.ensureSort r env(S d)t;;ret tt else ret tt)=
      (if full then t<-CoreReduction.infer r env d e1;;CoreReduction.ensureSort r env d t;;ret tt else ret tt)).
    { destruct full;[apply domain_check;assumption|reflexivity]. }
    rewrite hcheck;apply bind_unchanged;intros u hu.
    rewrite <-(SourceShiftInferenceGuards.opening p d e2 e1 hpd).
    eapply bind_map;[apply full_shift;[exact shifts|lia|apply frame_open;assumption]|intros bt hbt].
    cbn[mapResult ret shift];rewrite SourceShift.abstraction by exact hpd;reflexivity.
  - apply SourceReduction.frame_pi in he as[hA[hB[hbound hleaves]]].
    eapply bind_map;[apply full_shift;[exact shifts|exact hpd|exact hA]|intros tty htty].
    rewrite(SourceShiftInferenceGuards.sort env r shifts p d tty hpd(full_frames env r frames d e1 tty hA htty)).
    apply bind_unchanged;intros u hu;rewrite <-(SourceShiftInferenceGuards.opening p d e2 e1 hpd).
    assert(hopen:Frame(S d)(instantiate1 e2(EFVar d e1)0))by(apply frame_open;assumption).
    eapply bind_map;[apply full_shift;[exact shifts|lia|exact hopen]|intros bt hbt].
    rewrite(SourceShiftInferenceGuards.sort env r shifts p(S d)bt ltac:(lia)(full_frames env r frames(S d)_ bt hopen hbt)).
    apply bind_unchanged;intros v hv;reflexivity.
  - apply SourceReduction.frame_let in he as[hty[hv[hb[hbound hleaves]]]].
    assert(hcheck:(if full then tty<-CoreReduction.infer r env(S d)(shift p e1);;CoreReduction.ensureSort r env(S d)tty;;
      tv<-CoreReduction.infer r env(S d)(shift p e2);;eq<-CoreReduction.defeq r env(S d)tv(shift p e1);;guard eq Invalid ParameterMismatch else ret tt)=
      (if full then tty<-CoreReduction.infer r env d e1;;CoreReduction.ensureSort r env d tty;;
      tv<-CoreReduction.infer r env d e2;;eq<-CoreReduction.defeq r env d tv e1;;guard eq Invalid ParameterMismatch else ret tt)).
    { destruct full;[apply let_check;assumption|reflexivity]. }
    rewrite hcheck;apply bind_unchanged;intros u hu;rewrite <-SourceShift.instantiate.
    apply full_shift;[exact shifts|exact hpd|apply frame_instantiate;assumption].
  - destruct l;[destruct(CoreLiterals.CoreLiterals.natLitSupported env)|destruct(CoreLiterals.CoreLiterals.strLitSupported env)];reflexivity.
  - eapply bind_map;[apply full_shift;[exact shifts|exact hpd|exact he]|intros te hte].
    eapply bind_map;[apply normal_shift;[exact shifts|exact hpd|exact(full_frames env r frames d e te he hte)]|intros w hw].
    apply SourceShiftInferenceGuards.projection;exact projections.
Qed.
End Simulation.
End SourceShiftInference.
Print Assumptions SourceShiftInference.body.
