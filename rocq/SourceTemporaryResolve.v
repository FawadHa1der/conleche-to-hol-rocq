(** Raw stored syntax survives temporary former insertion. The actual
    checker derives normalization support from stored syntax, inherited
    basis recursors and certified native outputs. No semantic equality is
    used to infer syntactic name resolution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot FormerCheckFacts AcceptedNameContext
  TemporarySyntaxScopes BasisRecursorDispatch SourceBasisEnvironment SourceBasisRestrictions SourceResolveSyntax
  SourceResolveStored SourceResolveMajor SourceResolveNative SourceKnotResolution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTemporaryResolve.
Import BlockInstallation SourceResolveSyntax.
Module B:=InductiveBlocks.
Module RS:=SourceResolveStored.
Lemma formers:forall cvs p rec start env0 env,RS.Names env0 env->RS.Stored env->
  Forall(fun cv=>R env0(cv_type cv))cvs->RS.Stored(B.consBlockInds p rec cvs start env).
Proof.
  induction cvs as[|a cvs ih];intros p rec start env0 env names stored checked;[exact stored|].
  inversion checked;subst;cbn[B.consBlockInds];apply(ih p rec(S start)env0).
  - intros n hn;apply RS.cons_names;apply names;exact hn.
  - apply RS.cons;[exact stored|split;[exact(RS.expression env0 env names _ H1)|split;[intros v he;discriminate|exact I]]].
  - assumption.
Qed.
Theorem stored:forall ops env0 env1 rawp p rec cvs,
  checkBlockInds ops env0 rawp rec=ret(env1,(cvs,p))->RS.Stored env0->RS.Stored env1.
Proof.
  intros ops env0 env1 rawp p rec cvs hr hs;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ hr).
  apply(formers cvs p rec 0 env0 env0);[intros n hn;exact hn|exact hs|].
  apply Forall_forall;intros cv hc;apply(AcceptedNameContext.checked ops env0 cv).
  exact(AcceptedNameContext.stored ops env0 env1 rawp p rec cvs hr cv hc).
Qed.
Theorem heads:forall env,BasisRecursorDispatch.Recursors env->SourceResolveMajor.Installed env.
Proof.
  intros env recursors c cv mi rp rules hf rl hin heta cvj np nf T us cvT caps hctor hresult hT.
  pose proof(recursors c cv mi rp rules hf)as hb.
  destruct(SourceBasisEnvironment.recursors c cv mi rp rules hb)as[hc|[hc|[hc|[hc|[hc|hc]]]]];subst c;
    vm_compute in hb;inversion hb;subst;cbn in hin;
    repeat(destruct hin as[<-|hin];[discriminate|]);contradiction.
Qed.
Theorem whnf:forall env,RS.Stored env->BasisRecursorDispatch.Recursors env->env_tables env=[]->
  SourceResolveNative.Installed env->forall fuel mode d e nf,
  opWhnf(CoreKnot.opsAt mode fuel)env d e=ret nf->constsResolve env e=true->constsResolve env nf=true.
Proof.
  intros env hs hr ht hn fuel mode d e nf hh he.
  eapply(SourceKnotResolution.whnf env(RS.types env hs)(RS.values env hs)(RS.rules env hs)) with(fuel:=fuel)(mode:=mode)(d:=d)(e:=e).
  - intros n i entry hf;rewrite(SourceBasisRestrictions.projection_missing env ht n i)in hf;discriminate.
  - exact(heads env hr).
  - exact hn.
  - exact hh.
  - exact he.
Qed.
End SourceTemporaryResolve.
Print Assumptions SourceTemporaryResolve.whnf.
