(** Actual iota firing guards commute with depth renaming. Stored type and
    nested-pin premises come from the maintained source scope invariants. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution CoreReduction SourceFrame SourceScopes
  SourceShift SourceShiftCalls SourceShiftLists SourceShiftIotaLists CachedStoredFrames.
Unset Implicit Arguments.
Module SourceShiftFireCheck.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Theorem fire:forall mode c cv mI rP rules cj cvj np nf rl us usj xs ms p d,
  Env_find env c=Some(CIRec cv mI rP rules) ->Env_find env cj=Some(CICtor cvj np nf) ->In rl rules ->
  length xs=mI+1 ->p<=d ->Forall(Frame d)xs ->Forall(Frame d)ms ->
  IotaExecution.fireCheck mode(CoreReduction.checkerOps r)env(S d)cv mI rP rl cvj us usj(map(shift p)xs)(map(shift p)ms)=
  IotaExecution.fireCheck mode(CoreReduction.checkerOps r)env d cv mI rP rl cvj us usj xs ms.
Proof.
  intros mode c cv mI rP rules cj cvj np nf rl us usj xs ms p d hrec hctor hin hlen hpd hx hm.
  assert(hpins:forall lvls pins,rr_fire rl=FireNested lvls pins ->Forall(fun pin=>hasFvar pin=false)pins).
  { intros lvls pins hr;pose proof(proj2(rules_scope c cv mI rP rules hrec)rl lvls pins hin hr)as h.
    apply Forall_forall;intros pin hp;exact(proj1(proj1(Forall_forall _ _)h pin hp)). }
  pose proof(CachedStoredFrames.comparands env rules_scope c cv mI rP rules hrec rl hin d us(cv_lparams cvj)xs hlen hx)as hcmp.
  pose proof(CachedStoredFrames.stored_type env scopes cj(CICtor cvj np nf)hctor d usj)as ht;cbn[toConstantVal]in ht.
  destruct(SourceScopes.declaration_scope env scopes cj(CICtor cvj np nf)hctor)as[_[hf hb]];cbn[toConstantVal]in hf.
  assert(hfixed:shift p(instantiateLevels(cv_lparams cvj)usj(cv_type cvj))=instantiateLevels(cv_lparams cvj)usj(cv_type cvj)).
  { rewrite SourceShift.levels,SourceShift.closed_self by exact hf;reflexivity. }
  pose proof(SourceShiftIotaLists.certificates env r shifts frames ms p d _ hpd ht hm)as hcert;rewrite hfixed in hcert.
  assert(hi:Forall(Frame d)(skipn rP(firstn mI xs)))by(apply SourceShiftLists.skip_frames,SourceShiftLists.first_frames;exact hx).
  pose proof(SourceShiftIotaLists.indices env r shifts p d mI rP(rr_ctorParams rl)_ ms _ hpd ht hm hi)as hidx;rewrite hfixed in hidx.
  unfold IotaExecution.fireCheck;rewrite(SourceShiftIotaLists.comparands rl(cv_lparams cv)us(cv_lparams cvj)xs rP p hpins);cbn[fst snd].
  destruct(verifiedChecks mode&&IotaExecution.iotaCase3 env rl cvj(fst(IotaExecution.recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)xs rP)));[|reflexivity].
  apply bind_equal;intros levelOk hl;destruct levelOk;[|reflexivity].
  rewrite firstn_map,(SourceShiftLists.comparison env r shifts _ _ p d hpd(SourceShiftLists.first_frames d ms(rr_ctorParams rl)hm)hcmp).
  apply bind_equal;intros paramsOk hp;destruct paramsOk;[|reflexivity].
  rewrite hcert;apply bind_equal;intros certsOk hc;destruct certsOk;[|reflexivity].
  rewrite firstn_map,skipn_map;exact hidx.
Qed.
End Simulation.
End SourceShiftFireCheck.
Print Assumptions SourceShiftFireCheck.fire.
