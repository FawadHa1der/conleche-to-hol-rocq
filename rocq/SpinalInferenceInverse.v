(** Recover the exact checked argument chain from an executed full source
    application. Fuel may increase to combine calls; every returned chain
    is an execution of the original pure knot, including eager arguments. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference CoreKnot
  ResultRefinement CoreFuelMonotonicity SpinalInference.
Import ListNotations.
Unset Implicit Arguments.
Module SpinalInferenceInverse.
Import BlockInstallation CoreReduction CoreKnot ResultRefinement SpinalInference.
Lemma chain_refines:forall full p q,CallsRefine p q->forall args env d ty,
  Refines(chain full p env d ty args)(chain full q env d ty args).
Proof.
  intros full p q refinement args;induction args;intros env d ty;cbn[chain].
  - apply reflexive.
  - apply bind_refines;[apply step_refines;exact refinement|intro next;apply IHargs].
Qed.
Theorem inverse:forall args mode env d head fuel out,
  infer(pureKnot mode fuel)env d(mkAppN head args)=ret out->
  exists headFuel chainFuel ty,infer(pureKnot mode headFuel)env d head=ret ty /\
    chain true(pureKnot mode chainFuel)env d ty args=ret out.
Proof.
  induction args as[|a args ih];intros mode env d head fuel out run.
  - exists fuel,0,out;split;[exact run|reflexivity].
  - destruct(ih mode env d(EApp head a)fuel out run)as[headFuel[chainFuel[ty[headRun tailRun]]]].
    destruct headFuel as[|headFuel];[discriminate|].
    change(infer(view true(pureKnot mode(S headFuel)))env d(EApp head a)=ret ty)in headRun.
    rewrite application_body in headRun;apply bind_ok in headRun as[start[initial stepRun]].
    exists headFuel,(Nat.max headFuel chainFuel),start;split;[exact initial|].
    cbn[chain];rewrite(step_refines true _ _
      (CoreFuelMonotonicity.all_slots headFuel(Nat.max headFuel chainFuel)(Nat.le_max_l _ _)mode)
      env d start a ty stepRun);cbn[bind ret].
    exact(chain_refines true _ _
      (CoreFuelMonotonicity.all_slots chainFuel(Nat.max headFuel chainFuel)(Nat.le_max_r _ _)mode)
      args env d ty out tailRun).
Qed.
Theorem constant:forall args mode env d n us ci fuel out,
  Env_find env n=Some ci->infer(pureKnot mode fuel)env d(mkAppN(EConst n us)args)=ret out->
  length us=length(cv_lparams(toConstantVal ci)) /\exists chainFuel,
    chain true(pureKnot mode chainFuel)env d
      (instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))args=ret out.
Proof.
  intros args mode env d n us ci fuel out found run.
  destruct(inverse args mode env d(EConst n us)fuel out run)as[headFuel[chainFuel[ty[headRun tailRun]]]].
  destruct headFuel as[|headFuel];[discriminate|].
  change(CoreInference.body true(pureKnot mode headFuel)env d(EConst n us)=ret ty)in headRun.
  cbn[CoreInference.body]in headRun;rewrite found in headRun.
  apply bind_ok in headRun as[[][arity result]];apply guard_ok in arity as[arity _];apply Nat.eqb_eq in arity.
  inversion result;subst ty;split;[exact arity|exists chainFuel;exact tailRun].
Qed.
End SpinalInferenceInverse.
Print Assumptions SpinalInferenceInverse.constant.
