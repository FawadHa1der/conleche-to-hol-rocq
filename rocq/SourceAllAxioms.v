(** Every successful actual source axiom arm constructs a model. Standard
    and compiler-trust values are proved from accepted pins; ofReduce uses
    the persistent identity certificate; sorryAx is skipped as upstream. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  EnvironmentGrowth BlockInstall CoreReduction CoreKnot SourceCheckDecl SourceCanon
  SourceAxiomPins SourceTrustStage SourceInductiveStage SourcePinnedAxioms
  SourceAxiomInvariant SourcePartialInvariant SourceReduceInvariant SourceTrustedAxiom.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAllAxioms.
Import BlockInstallation CoreReduction CoreKnot.
Module A:=SourceAxiomPins.
Module T:=SourceTrustStage.
Module I:=SourcePartialInvariant.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.
Lemma installed : forall env(m:EnvModel env)header
  (out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env))),
  I.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  checkConstantVal ops env header=ret tt ->Name_mem(cv_name header)T.reduceOpNames=false ->
  EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out) ->
  I.Holds C M H(mkEnv(CIAxiom header::env_consts env)(env_tables env))out /\
    SourceReduceInvariant.Certified(mkEnv(CIAxiom header::env_consts env)(env_tables env))out.
Proof.
  intros env m header out old cert hc hn hg;split.
  - exact(SourceAxiomInvariant.preserves C M H env m ops header out old hc hg).
  - eapply SourceReduceInvariant.conservative;[exact hg|exact cert|].
    intros c hcn hs;exact(SourceTrustedAxiom.stored_reflect env header hn c hcn hs).
Qed.
Theorem step : forall env(m:EnvModel env)header out,
  I.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  SourceCheckDecl.axiom ops env header=ret out ->
  exists outModel:EnvModel out,I.Holds C M H out outModel /\SourceReduceInvariant.Certified out outModel.
Proof.
  intros env m header out old cert hr;unfold SourceCheckDecl.axiom in hr.
  destruct(Name_eqb(cv_name header)quotSoundName)eqn:hquot.
  - unfold SourceInductiveStage.quotientSound in hr;destruct(SourceCanon.infoEqFast _ _)in hr;[|discriminate].
    inversion hr;subst out;exists m;auto.
  - apply bind_ok in hr as[[][hc hr]].
    set(calls:=fun phi=>I.core C M H env m old phi fuel mode verified).
    destruct(A.stdAxiomOk env header)eqn:hstd.
    + inversion hr;subst out.
      destruct(SourcePinnedAxioms.standard env m r calls M header hstd hc)as[out hg].
      exists out;apply(installed env m header out old cert hc);[|exact hg].
      destruct(A.accepted_type env header hstd)as[he | he];rewrite he;reflexivity.
    + destruct(Name_eqb(cv_name header)T.trustCompilerName)eqn:htrust.
      * destruct(T.trustCompilerOk env header)eqn:ht;[|discriminate];inversion hr;subst out.
        destruct(SourceAxiomInvariant.trust_compiler C M H env m ops header old hc ht)as[out[ho hg]].
        exists out;apply(installed env m header out old cert hc);[|exact hg].
        apply Name_eqb_eq in htrust;rewrite htrust;reflexivity.
      * destruct(Name_eqb(cv_name header)T.ofReduceNatName ||Name_eqb(cv_name header)T.ofReduceBoolName)eqn:hreduce.
        -- destruct(T.ofReduceAxOk env header)eqn:ht;[|discriminate];inversion hr;subst out.
           assert(hstored:T.reduceStoredOk env(T.ofReduceOp(cv_name header))=true).
           { unfold T.ofReduceAxOk in ht;apply andb_true_iff in ht as[ht _];apply andb_true_iff in ht as[_ ht];exact ht. }
           destruct(cert _ (SourceTrustedAxiom.reduce_name(cv_name header))hstored)as[hres hid].
           destruct(SourceAxiomInvariant.of_reduce C M H env m fuel mode header old verified hc ht hid)as[out[ho hg]].
           exists out;apply(installed env m header out old cert hc);[|exact hg].
           apply orb_true_iff in hreduce as[hn|hn];apply Name_eqb_eq in hn;rewrite hn;reflexivity.
        -- destruct(Name_eqb(cv_name header)A.propextName ||Name_eqb(cv_name header)A.choiceName);[discriminate|].
           destruct(Name_eqb(cv_name header)sorryAxName);[|discriminate].
           inversion hr;subst out;exists m;auto.
Qed.
End Model.
End SourceAllAxioms.
Print Assumptions SourceAllAxioms.step.
