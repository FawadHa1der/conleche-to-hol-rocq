(** Observed serial file executions reach the primitive foundation through
    their actual Fast parse and fully constructed rich checker.  The
    foundation laws and metatheory are explicit, as in the pure endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 SourceCapableFoundation SourceDiagnosticFoundation SourceDiagnosticFrontend SourceDiagnosticSerialIO SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceSerialFoundation.
Module F:=SourceDiagnosticFrontend.
Local Opaque SourceDiagnosticSerialIO.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted path chunk events parsed prepared out:
 Runs(SourceDiagnosticSerialIO.run mode pins path chunk)events(Normal(F.Checked parsed prepared(inr out)))->
 exists model:EnvModel out,inhabited(SourceCapableFoundation.State C M H out model).
Proof.
 intro Run;pose proof(SourceDiagnosticSerialIO.checker_result mode pins path chunk events parsed prepared(inr out)Run)as Checked.
 exact(SourceDiagnosticFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta _ out Checked).
Qed.
Theorem model_exists path chunk events parsed prepared out:
 Runs(SourceDiagnosticSerialIO.run mode pins path chunk)events(Normal(F.Checked parsed prepared(inr out)))->
 inhabited(Model out).
Proof. intro Run;destruct(accepted path chunk events parsed prepared out Run)as[model State];constructor;exact(Model_of_EnvModel model). Qed.
Theorem no_false_constant path chunk events parsed prepared out ci:
 Runs(SourceDiagnosticSerialIO.run mode pins path chunk)events(Normal(F.Checked parsed prepared(inr out)))->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intro Run;pose proof(SourceDiagnosticSerialIO.checker_result mode pins path chunk events parsed prepared(inr out)Run)as Checked.
 exact(SourceDiagnosticFoundation.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta _ out ci Checked).
Qed.
End Foundation.
End SourceSerialFoundation.
Print Assumptions SourceSerialFoundation.accepted.
Print Assumptions SourceSerialFoundation.no_false_constant.
