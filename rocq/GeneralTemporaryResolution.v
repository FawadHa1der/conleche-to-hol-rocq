(** Raw name support across temporary former installation over arbitrary
    installed families. It transports stored syntax and actual selected eta
    heads; semantic equality is never used as a substitute for resolution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall CoreKnot
  EnvironmentGrowth ResolvedReading SourceModelExtension SourceTemporaryData SourceTemporaryResolve
  SourceResolveStored SourceResolveSyntax SourceResolveMajor SourceResolveNative SourceKnotResolution
  TemporarySyntaxScopes TemporaryConstructorTargets SourceTablePresence.
Unset Implicit Arguments.
Module GeneralTemporaryResolution.
Import BlockInstallation.
Section Stage.
Context{V:Type}{ST:SetTheory V}.
Variables(ops:CheckerOps)(env0 env1:Env)(cval0 cval1:Name->(Name->nat)->V)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis stored0:SourceResolveStored.Stored env0.
Hypothesis heads0:SourceResolveMajor.Installed env0.
Hypothesis projections0:SourceResolveSyntax.Projections env0.
Hypothesis presence0:SourceTablePresence.Holds env0.
Local Definition extension:=SourceModelExtension.grows _ _ _ _ growth.
Lemma names:SourceResolveStored.Names env0 env1.
Proof.
  intros n hn;apply(ResolvedReading.resolved_extend env0 env1
    (SourceModelExtension.lookup _ _ _ _ extension)n hn).
Qed.
Lemma stored:SourceResolveStored.Stored env1.
Proof. exact(SourceTemporaryResolve.stored _ _ _ _ _ _ _ accepted stored0). Qed.
Lemma heads:SourceResolveMajor.Installed env1.
Proof.
  intros name cv mi rp rules hr rule hin heta ctor np nf T us former caps hc ht hf.
  pose proof hr as hr0;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in hr0;
    apply TemporarySyntaxScopes.recursor_back in hr0.
  pose proof hc as hc0;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in hc0;
    apply TemporaryConstructorTargets.constructor_back in hc0.
  assert(hresolved:resolved env0 T=true).
  { eapply TemporaryConstructorTargets.target_old;[exact accepted|exact(SourceResolveStored.types env0 stored0)|exact hc|exact ht]. }
  destruct(ResolvedReading.resolved_find env0 T hresolved)as[ci hci].
  pose proof(SourceModelExtension.lookup _ _ _ _ extension T ci hci)as hci1;
    rewrite hf in hci1;inversion hci1;subst ci.
  apply names;exact(heads0 name cv mi rp rules hr0 rule hin heta ctor np nf T us former caps hc0 ht hci).
Qed.
Lemma projections:SourceResolveSyntax.Projections env1.
Proof.
  intros n i entry hf;rewrite(proj2(SourceTemporaryData.tables env0 cval0 env1 cval1 growth presence0)n i)in hf.
  exact(SourceResolveStored.expression env0 env1 names _(projections0 n i entry hf)).
Qed.
Theorem whnf:SourceResolveNative.Installed env1->forall fuel mode dep e nf,
  opWhnf(CoreKnot.opsAt mode fuel)env1 dep e=ret nf->
  constsResolve env1 e=true->constsResolve env1 nf=true.
Proof.
  intros native fuel mode dep e nf hr he.
  exact(SourceKnotResolution.whnf env1(SourceResolveStored.types env1 stored)
    (SourceResolveStored.values env1 stored)(SourceResolveStored.rules env1 stored)
    projections heads native fuel mode dep e nf hr he).
Qed.
End Stage.
End GeneralTemporaryResolution.
Print Assumptions GeneralTemporaryResolution.whnf.
