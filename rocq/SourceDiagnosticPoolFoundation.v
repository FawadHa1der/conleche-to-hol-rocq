(** Acceptance by the computed reference/task pool reaches the primitive
    foundation through the same complete declaration checker. This is the
    value-level two-phase endpoint, not a native runtime refinement. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 SourceCapableFoundation SourceDiagnosticFoundation SourceDiagnosticPooledDeclarations.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolFoundation.
Local Opaque SourceDiagnosticPooledDeclarations.run SourceDiagnosticComplete.SourceDiagnosticComplete.declarations.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds jobs out:SourceDiagnosticPooledDeclarations.run mode pins ds jobs=Some(inr out)->
 (exists model:EnvModel out,inhabited(SourceCapableFoundation.State C M H out model)) /\
 (forall ci,In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 rewrite SourceDiagnosticPooledDeclarations.exact;intro Result;injection Result;intro Checked;split.
 - exact(SourceDiagnosticFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta ds out Checked).
 - intro ci;exact(SourceDiagnosticFoundation.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta ds out ci Checked).
Qed.
End Foundation.
End SourceDiagnosticPoolFoundation.
Print Assumptions SourceDiagnosticPoolFoundation.accepted.
