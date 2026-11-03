(** Full Nat iota reduction and dispatcher case for the actual source knot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel Syntax Denotes Semantics
  BasisSyntax BlockInstall CoreReduction CoreKnot MajorPreparation IotaRunFacts SourceClaims SourceKnot
  SourceReduction SourceMajorVerified SourceNatMajor SourceNatReduction SourceNatPreparedExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNatKnotReduction.
Import BlockInstallation CoreReduction CoreKnot.
Module B:=BasisSyntax.
Module N:=NatValues.
Section Reduction.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_nat:Env_find env natName=Some B.natRaw.
Hypothesis find_zero:Env_find env natZeroName=Some B.natZeroRaw.
Hypothesis find_succ:Env_find env natSuccName=Some B.natSuccRaw.
Hypothesis find_rec:Env_find env natRecName=Some B.natRecRaw.
Hypothesis val_nat:forall psi,em_cval m natName psi=Ordinals.omega C M.
Hypothesis val_zero:forall psi,em_cval m natZeroName psi=P.empty C M.
Hypothesis val_succ:forall psi,em_cval m natSuccName psi=@N.natSuccV V C M H.
Hypothesis val_rec:forall psi,em_cval m natRecName psi=@N.natRecV V C M H(psi uParamName).
Section Run.
Variable(coreMode:CheckMode)(limit:nat).
Hypothesis io_calls:forall fuel d e T,fuel<=limit ->
  inferIO(pureKnot coreMode fuel)env d e=ret T ->SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls:forall fuel d a b,fuel<=limit ->
  whnf(pureKnot coreMode fuel)env d a=ret b ->SourceClaims.Red env m phi d a b.
Theorem run : forall fuel mode d l motive z s major reduct,
  fuel<=limit ->verifiedChecks mode=true ->
  MajorPreparation.runIota mode(majorCalls(pureKnot coreMode fuel))env d
    (mkAppN(EConst natRecName[l])[motive;z;s;major])=ret(Some reduct) ->
  SourceClaims.Red env m phi d(mkAppN(EConst natRecName[l])[motive;z;s;major])reduct.
Proof.
  intros fuel mode d l motive z s major reduct hf hv hr.
  destruct(SourceNatPreparedExecution.success env find_zero find_succ find_rec mode
    (majorCalls(pureKnot coreMode fuel))d l motive z s major reduct hr)as[prepared[hp cases]].
  assert(hprep:SourceClaims.Red env m phi d major prepared).
  { eapply SourceMajorVerified.prepare;
      [exact io_calls|exact whnf_calls|exact hf|exact hv|exact SourceNatPreparedExecution.no_eta|exact hp]. }
  eapply SourceReduction.trans.
  - exact(@SourceNatMajor.reduction V C M H env m phi find_rec val_rec d l motive z s major prepared hprep).
  - destruct cases as[[us[he hout]]|[us[n[he hout]]]];subst prepared reduct.
    + exact(@SourceNatReduction.zero V C M H env m phi find_nat find_zero find_succ find_rec
        val_nat val_zero val_succ val_rec d l us motive z s).
    + exact(@SourceNatReduction.successor V C M H env m phi find_nat find_zero find_succ find_rec
        val_nat val_zero val_succ val_rec d l us motive z s n).
Qed.
End Run.
Theorem dispatch : forall fuel mode,
  verifiedChecks mode=true ->
  (forall k mode',k<=fuel ->verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' k)) ->
  forall d e reduct us,getAppFn e=EConst natRecName us ->
    MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d e=ret(Some reduct) ->
    SourceClaims.Red env m phi d e reduct.
Proof.
  intros fuel mode hv lower d e reduct us hh hr.
  destruct(IotaRunFacts.iota_success mode(MajorPreparation.fullOps(majorCalls(pureKnot mode fuel)))
    (MajorPreparation.prepareMajor mode(majorCalls(pureKnot mode fuel)))env d e reduct hr)
    as[c[levels[cv[mi[rp[rules[prepared[hhead[hc[ha[hu rest]]]]]]]]]]].
  rewrite hh in hhead;inversion hhead;subst c levels.
  rewrite find_rec in hc;inversion hc;subst cv mi rp rules.
  change(length us=1)in hu;destruct us as[|l us];[discriminate|];destruct us;[|discriminate].
  change(length(getAppArgs e)=4)in ha.
  destruct(getAppArgs e)as[|motive args]eqn:hargs;[discriminate|].
  destruct args as[|z args];[discriminate|];destruct args as[|s args];[discriminate|].
  destruct args as[|major args];[discriminate|];destruct args;[|discriminate].
  pose proof(mkAppN_getApp e)as he;rewrite hh,hargs in he;rewrite <-he in hr|-*.
  eapply run with(coreMode:=mode)(limit:=fuel).
  - intros k depth x T hk hx;exact(SourceKnot.io_sound env m phi _ (lower k mode hk hv)depth x T hx).
  - intros k depth a b hk hx;exact(SourceKnot.whnf_sound env m phi _ (lower k mode hk hv)depth a b hx).
  - apply Nat.le_refl.
  - exact hv.
  - exact hr.
Qed.
End Reduction.
End SourceNatKnotReduction.
Print Assumptions SourceNatKnotReduction.run.
Print Assumptions SourceNatKnotReduction.dispatch.
