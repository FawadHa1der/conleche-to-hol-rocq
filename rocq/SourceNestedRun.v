(** The concrete pure source knot supplies the only operation law needed
    by full nested positivity extraction. All recursive checker calls and
    positivity calls are discharged; raw installed-syntax scopes remain
    explicit, as they are in the executable source pipeline. *)
From ConLeche Require Import Syntax BlockInstall BlockPositivity CoreReduction CoreKnot
  SourceFrame SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames
  SourceShiftCalls SourceKnotShift NestedPosDeriv NestedFieldDerivation NestedRunDerivation.
Unset Implicit Arguments.
Module SourceNestedRun.
Section Run.
Variables(env:Env)(ctx:BlockPositivity.NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules:CachedStoredFrames.RulesScope env.
Hypothesis rhs:CachedIotaFrames.RhsScope env.
Hypothesis projections:SourceProjectionFrames.Scoped env.
Hypothesis lookup:forall n,BlockPositivity.ctxFind ctx n=Env_find env n.
Hypothesis root:NestedPositivity.RootOk ctx.
Theorem run:forall mode coreFuel walkFuel,
  NestedFieldDerivation.RunDeriv(CoreKnot.opsAt mode coreFuel)env ctx
    (BlockPositivity.nestPos(CoreKnot.opsAt mode coreFuel)env ctx walkFuel).
Proof.
  intros mode coreFuel walkFuel;apply NestedRunDerivation.run;[exact scopes|exact lookup|exact root|].
  intros d e w executed framed.
  exact(SourceShiftCalls.normal_frames env(CoreKnot.pureKnot mode coreFuel)
    (SourceKnotShift.framed env scopes rhs projections coreFuel mode)d e w framed executed).
Qed.
End Run.
End SourceNestedRun.
Print Assumptions SourceNestedRun.run.
