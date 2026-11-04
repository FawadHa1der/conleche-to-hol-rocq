(** A fired cached projection returns an actual in-range constructor
    argument. Its frame follows from literal normalization and guard
    arithmetic, without a projection semantic-service assumption. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex MajorPreparation SourceFrame
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedLiteralReduction
  CachedProjectionReduction CachedIotaLists CachedIotaReduction.
Unset Implicit Arguments.
Module CachedProjectionFrames.
Import BlockInstallation SourceFrame CachedState CachedInvariant.
Lemma selected:forall mode fe d sn i c v,Frame d c ->CachedProjectionReduction.select mode fe sn i c=Some v ->Frame d v.
Proof.
  intros mode fe d sn i c v hc hr;unfold CachedProjectionReduction.select in hr.
  destruct(SourceIndex.findProj fe sn i)as[entry|];[|discriminate].
  destruct(getAppFn c);try discriminate.
  destruct(Name_eqb n(pe_ctor entry)&&(i<?pe_numFields entry)&&
    (length(getAppArgs c)=?pe_numParams entry+pe_numFields entry)&&
    (length l=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry l)eqn:hguard;[|discriminate].
  destruct(CachedProjectionReduction.projCertAtF fe(verifiedChecks mode)n(getAppArgs c));[|discriminate].
  inversion hr;subst;apply CachedIotaReduction.nth_frame;[apply CachedIotaLists.args_frame;exact hc|].
  repeat rewrite andb_true_iff in hguard;destruct hguard as[[[[hn hi]hlen]hu]hfire].
  apply Nat.ltb_lt in hi;apply Nat.eqb_eq in hlen;lia.
Qed.
Theorem result_frame:forall mode env fe r,
  (forall n,SourceIndex.find fe n=Env_find env n) ->CachedFramedCalls.Related mode env r ->
  forall s d sn i c v out,CSOK mode env s ->Frame d c ->
  CachedProjectionReduction.reduceProjCoreI mode r fe d sn i c s=ret(Some v,out) ->Frame d v.
Proof.
  intros mode env fe r lookup calls s d sn i c v out hs hc hr.
  unfold CachedProjectionReduction.reduceProjCoreI,bindC in hr;apply bind_ok in hr as[[w post][hw hr]];cbn[fst snd]in hr.
  destruct(CachedLiteralReduction.projection_simulation mode env fe r lookup calls s d c w post hs hc hw)as[hp[hf pure]].
  inversion hr;apply(selected mode fe d sn i w v hf);assumption.
Qed.
End CachedProjectionFrames.
Print Assumptions CachedProjectionFrames.result_frame.
