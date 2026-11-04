(** Close raw name-resolution preservation at the complete pure knot.
    All recursive operational premises are discharged by induction; the
    remaining premises concern concrete installed syntax and capabilities. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference CoreDefEq CoreKnot
  SourceResolveSyntax SourceResolveInference SourceResolveNative SourceResolveMajor SourceResolveReduction.
Unset Implicit Arguments.
Module SourceKnotResolution.
Import BlockInstallation SourceResolveSyntax CoreKnot.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreDefEq.defeqLoopFuel CoreDefEq.lamsFuel CoreKnot.checkFuel.
Lemma io_view:forall env r,Calls env r->Calls env(CoreReduction.ioView r).
Proof.
  intros env r h;constructor.
  - exact(SourceResolveSyntax.core env r h).
  - exact(SourceResolveSyntax.normal env r h).
  - exact(io env r h).
  - exact(io env r h).
Qed.
Section Knot.
Variable env:Env.
Hypothesis types:Types env.
Hypothesis values:Values env.
Hypothesis rules:Rules env.
Hypothesis projections:Projections env.
Hypothesis heads:SourceResolveMajor.Installed env.
Hypothesis native:SourceResolveNative.Installed env.
Theorem resolved:forall fuel mode,Calls env(pureKnot mode fuel).
Proof.
  induction fuel as[|fuel ih];intro mode;[constructor;intros;discriminate|].
  pose proof(ih mode)as calls;constructor.
  - intros cheap d e v he hr;change(CoreReduction.whnfCoreBody mode(pureKnot mode fuel)env cheap d e=ret v)in hr.
    eapply SourceResolveReduction.core_body;[exact calls|exact rules|exact heads|exact he|exact hr].
  - intros d e v he hr;change(CoreReduction.whnfBody(pureKnot mode fuel)env d e=ret v)in hr.
    eapply SourceResolveReduction.normal_body;[exact calls|exact values|exact native|exact he|exact hr].
  - intros d e v he hr;change(CoreInference.body true(pureKnot mode fuel)env d e=ret v)in hr.
    eapply SourceResolveInference.body;[exact calls|exact types|exact projections|exact he|exact hr].
  - intros d e v he hr;rewrite hereditary_io_slot in hr.
    eapply SourceResolveInference.body;[apply io_view;exact calls|exact types|exact projections|exact he|exact hr].
Qed.
Theorem whnf:forall fuel mode d e nf,
  CoreReduction.whnf(pureKnot mode fuel)env d e=ret nf->
  constsResolve env e=true->constsResolve env nf=true.
Proof. intros fuel mode d e nf hr he;exact(SourceResolveSyntax.normal env _(resolved fuel mode)d e nf he hr). Qed.
End Knot.
End SourceKnotResolution.
Print Assumptions SourceKnotResolution.whnf.
