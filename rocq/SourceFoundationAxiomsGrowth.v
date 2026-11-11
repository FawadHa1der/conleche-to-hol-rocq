(** Every actual axiom dispatcher arm retains the actual growth witness
    for the very same model in which the full foundation holds. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  EnvironmentGrowth BlockInstall CoreReduction CoreKnot SourceCheckDecl SourceCanon
  SourceAxiomPins SourceTrustStage SourceInductiveStage SourcePinnedAxioms
  SourceInstalledInvariant SourceDataInvariant SourceInstalledResolution SourceResolveStored
  SourceFoundation SourceFoundationValues SourceReduceInvariant SourceTrustedAxiom
  SourceTrustCompilerModel SourceOfReduceModel SourceFoundationAxioms.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFoundationAxiomsGrowth.
Import BlockInstallation CoreReduction CoreKnot.
Module A:=SourceAxiomPins.
Module T:=SourceTrustStage.
Module F:=SourceFoundation.
Module I:=SourceInstalledInvariant.
Module R:=SourceInstalledResolution.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.
Theorem step:forall env(model:EnvModel env)header next,F.Holds C M H env model->
  SourceCheckDecl.axiom ops env header=ret next->exists nextModel:EnvModel next,F.Holds C M H next nextModel /\
  EnvironmentGrowth.Grows env(em_cval model)next(em_cval nextModel).
Proof.
  intros env model header next old hr;unfold SourceCheckDecl.axiom in hr.
  destruct(Name_eqb(cv_name header)quotSoundName)eqn:hquot.
  - unfold SourceInductiveStage.quotientSound in hr;destruct(SourceCanon.infoEqFast _ _)in hr;[|discriminate].
    inversion hr;subst next;exists model;split;[exact old|constructor].
  - apply bind_ok in hr as[[][hc hr]].
    set(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
    destruct(A.stdAxiomOk env header)eqn:hstd.
    + inversion hr;subst next.
      destruct(SourcePinnedAxioms.standard env model r calls M header hstd hc)as[next hg].
      exists next;split;[|exact hg];apply(SourceFoundationAxioms.installed C M H fuel mode env model header next old hc);[|exact hg].
      destruct(A.accepted_type env header hstd)as[he|he];rewrite he;reflexivity.
    + destruct(Name_eqb(cv_name header)T.trustCompilerName)eqn:htrust.
      * destruct(T.trustCompilerOk env header)eqn:ht;[|discriminate];inversion hr;subst next.
        destruct(SourceTrustCompilerModel.model env model header(proj1(checkConstantVal_inv ops env header hc))ht)as[next hg].
        exists next;split;[|exact hg];apply(SourceFoundationAxioms.installed C M H fuel mode env model header next old hc);[|exact hg].
        apply Name_eqb_eq in htrust;rewrite htrust;reflexivity.
      * destruct(Name_eqb(cv_name header)T.ofReduceNatName||Name_eqb(cv_name header)T.ofReduceBoolName)eqn:hreduce.
        -- destruct(T.ofReduceAxOk env header)eqn:ht;[|discriminate];inversion hr;subst next.
           assert(hstored:T.reduceStoredOk env(T.ofReduceOp(cv_name header))=true).
           { unfold T.ofReduceAxOk in ht;apply andb_true_iff in ht as[ht _];apply andb_true_iff in ht as[_ ht];exact ht. }
           destruct(F.reduce C M H env model old _ (SourceTrustedAxiom.reduce_name(cv_name header))hstored)as[hres hid].
           destruct(SourceOfReduceModel.install env model r calls header hc ht hid)as[next hg].
           exists next;split;[|exact hg];apply(SourceFoundationAxioms.installed C M H fuel mode env model header next old hc);[|exact hg].
           apply orb_true_iff in hreduce as[hn|hn];apply Name_eqb_eq in hn;rewrite hn;reflexivity.
        -- destruct(Name_eqb(cv_name header)A.propextName||Name_eqb(cv_name header)A.choiceName);[discriminate|].
           destruct(Name_eqb(cv_name header)sorryAxName);[|discriminate].
           inversion hr;subst next;exists model;split;[exact old|constructor].
Qed.
End Model.
End SourceFoundationAxiomsGrowth.
Print Assumptions SourceFoundationAxiomsGrowth.step.
