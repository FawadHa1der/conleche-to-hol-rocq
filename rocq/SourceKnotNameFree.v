(** Close deep member-name absence preservation at the complete pure knot.
    All recursive operational premises are discharged by induction; the
    remaining premises concern concrete installed syntax and capabilities. *)
From ConLeche Require Import Syntax MemberNameSyntax BlockInstall CoreReduction CoreInference CoreDefEq CoreKnot
  SourceNameFreeSyntax SourceNameFreeInference SourceNameFreeLiteral SourceNameFreeNative SourceNameFreeMajor SourceNameFreeReduction.
Unset Implicit Arguments.
Module SourceKnotNameFree.
Import BlockInstallation SourceNameFreeSyntax CoreKnot.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreDefEq.defeqLoopFuel CoreDefEq.lamsFuel CoreKnot.checkFuel.
Lemma io_view:forall env names r,Calls env names r->Calls env names(CoreReduction.ioView r).
Proof.
  intros env names r h;constructor.
  - exact(SourceNameFreeSyntax.core env names r h).
  - exact(SourceNameFreeSyntax.normal env names r h).
  - exact(io env names r h).
  - exact(io env names r h).
Qed.
Section Knot.
Variable env:Env.
Variable names:list Name.
Hypothesis types:Types env names.
Hypothesis values:Values env names.
Hypothesis rules:Rules env names.
Hypothesis projections:Projections env names.
Hypothesis heads:SourceNameFreeMajor.Installed env names.
Hypothesis native:SourceNameFreeNative.Installed env names.
Hypothesis constructors:Constructors env names.
Hypothesis nat_names:SourceNameFreeLiteral.NatNames env names.
Hypothesis string_names:SourceNameFreeLiteral.StringNames env names.
Theorem resolved:forall fuel mode,Calls env names(pureKnot mode fuel).
Proof.
  induction fuel as[|fuel ih];intro mode;[constructor;intros;discriminate|].
  pose proof(ih mode)as calls;constructor.
  - intros cheap d e v he hr;change(CoreReduction.whnfCoreBody mode(pureKnot mode fuel)env cheap d e=ret v)in hr.
    eapply SourceNameFreeReduction.core_body;[exact calls|exact rules|exact heads|exact constructors|exact nat_names|exact string_names|exact he|exact hr].
  - intros d e v he hr;change(CoreReduction.whnfBody(pureKnot mode fuel)env d e=ret v)in hr.
    eapply SourceNameFreeReduction.normal_body;[exact calls|exact values|exact native|exact he|exact hr].
  - intros d e v he hr;change(CoreInference.body true(pureKnot mode fuel)env d e=ret v)in hr.
    eapply SourceNameFreeInference.body;[exact calls|exact types|exact projections|exact nat_names|exact string_names|exact he|exact hr].
  - intros d e v he hr;rewrite hereditary_io_slot in hr.
    eapply SourceNameFreeInference.body;[apply io_view;exact calls|exact types|exact projections|exact nat_names|exact string_names|exact he|exact hr].
Qed.
Theorem whnf:forall fuel mode d e nf,
  CoreReduction.whnf(pureKnot mode fuel)env d e=ret nf->
  MemberNameSyntax.occDeep names e=false->MemberNameSyntax.occDeep names nf=false.
Proof. intros fuel mode d e nf hr he;exact(SourceNameFreeSyntax.normal env names _(resolved fuel mode)d e nf he hr). Qed.
End Knot.
End SourceKnotNameFree.
Print Assumptions SourceKnotNameFree.whnf.
