(** The actual indexed cached former batch replays the full pure former
    installation at one finite fuel. Cache backing is stated at the old
    environment; CheckerC flushes before checking the new environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot SourceIndex
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks
  CachedBlockInstall CachedBlockQueries CachedFormerChecks CachedFormerAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFormerInstallation.
Import BlockInstallation CachedState CachedInvariant CachedDeclarationChecks.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem installed:forall s raw rec q out,CSOK mode env s->
  K.checkBlockInds(CachedBlockQueries.operations r)(SourceIndex.make env)raw rec s=ret(q,out)->
  CSOK mode env out/\exists fuel next cvs shape,q=(SourceIndex.make next,(cvs,shape))/\
    checkBlockInds(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env raw rec=ret(next,(cvs,shape)).
Proof.
  intros s raw rec q out hs hr;unfold K.checkBlockInds in hr.
  destruct(B.bs_members raw)as[|m ms]eqn:hm;[discriminate|].
  apply bind_run in hr as[[cv u][post[hc hr]]];apply bind_run in hr as[rest[post'[hcs hr]]].
  apply bind_run in hr as[[][final[ha hr]]];inversion hr;subst q out.
  destruct(CachedFormerChecks.tele mode env r calls s(B.bs_nP raw)m cv u post hs hc)as[hp[hcv[fc hfc]]].
  destruct(CachedFormerChecks.teles mode env r calls ms post(B.bs_nP raw)rest post' hp hcs)as[hp'[hframes[fs hfs]]].
  destruct(CachedFormerAgreement.agree mode env r calls rest post'(B.bs_nP raw)cv u final hp' hcv hframes ha)as[ho[fa hfa]].
  split;[exact ho|].
  exists(Nat.max fc(Nat.max fs fa)),(B.consBlockInds(B.withSort raw u)rec(cv::map fst rest)0 env),(cv::map fst rest),(B.withSort raw u).
  split;[rewrite SourceIndex.push_make,K.formers_make;reflexivity|].
  unfold checkBlockInds;rewrite hm.
  rewrite(CachedFormerChecks.tele_monotone mode fc(Nat.max fc(Nat.max fs fa))(Nat.le_max_l _ _)env(B.bs_nP raw)m(cv,u)hfc);cbn[bind ret fst snd].
  rewrite(CachedFormerChecks.teles_monotone mode fs(Nat.max fc(Nat.max fs fa))ltac:(lia)env(B.bs_nP raw)ms rest hfs);cbn[bind ret].
  rewrite(CachedFormerAgreement.monotone mode fa(Nat.max fc(Nat.max fs fa))ltac:(lia)env(B.bs_nP raw)cv u rest tt hfa);reflexivity.
Qed.
End Simulation.
End CachedFormerInstallation.
Print Assumptions CachedFormerInstallation.installed.
