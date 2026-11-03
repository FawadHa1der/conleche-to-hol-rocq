(** A recursor with no stored rules cannot fire, regardless of preparation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall IotaExecution IotaRunFacts MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEmptyIota.
Import BlockInstallation.
Theorem no_run : forall env c cv mi rp mode calls d e us reduct,
  Env_find env c=Some(CIRec cv mi rp[]) ->getAppFn e=EConst c us ->
  MajorPreparation.runIota mode calls env d e=ret(Some reduct) ->False.
Proof.
  intros env c cv mi rp mode calls d e us reduct hfind hhead hr.
  destruct(IotaRunFacts.iota_success mode(MajorPreparation.fullOps calls)
    (MajorPreparation.prepareMajor mode calls)env d e reduct hr)
    as(c'&levels&cv'&mi'&rp'&rules&prepared&hh&hc&ha&hu&ht&hp&hf).
  rewrite hhead in hh;inversion hh;subst c' levels.
  rewrite hfind in hc;inversion hc;subst cv' mi' rp' rules.
  destruct(IotaRunFacts.prepared_success mode(MajorPreparation.fullOps calls)env d cv mi rp[]us
    (getAppArgs e)prepared reduct hf)as[cj[usj[cvj[np[nf[rl[_[_[hfound _]]]]]]]]].
  discriminate.
Qed.
End SourceEmptyIota.
Print Assumptions SourceEmptyIota.no_run.
