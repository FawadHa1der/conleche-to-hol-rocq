(** Constructed foundation and cached-checker soundness after normal-return
    serial streaming execution. Native IO/compiler semantics remain separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 ExportLocated ExportSerialTrace SourceSerialFrontend SourceFastFrontend SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteSerial.
Local Opaque SourceFastFrontend.run SourceSerialFrontend.run ExportLocated.addressSpace.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model_exists reads parsed out:
 ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init[]0 0 reads parsed->
 SourceSerialFrontend.run mode pins parsed=inr out->inhabited(Model out).
Proof.
 intros Run Accepted;exact(SourceCompleteFast.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta
 (ExportSerialTrace.input reads)out(SourceSerialFrontend.accepted mode pins reads parsed out Run Accepted)).
Qed.
Theorem no_false_constant reads parsed out ci:
 ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init[]0 0 reads parsed->
 SourceSerialFrontend.run mode pins parsed=inr out->In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros Run Accepted;apply(SourceCompleteFast.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta
 (ExportSerialTrace.input reads)out ci(SourceSerialFrontend.accepted mode pins reads parsed out Run Accepted)).
Qed.
Theorem checker reads parsed out:
 ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init[]0 0 reads parsed->
 SourceSerialFrontend.run mode pins parsed=inr out->exists model:EnvModel out,
 forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intros Run Accepted;exact(SourceCompleteFast.checker C M H mode pins verified OccChoice TupleExt TreeMeta
 (ExportSerialTrace.input reads)out(SourceSerialFrontend.accepted mode pins reads parsed out Run Accepted)).
Qed.
End Foundation.
End SourceCompleteSerial.
Print Assumptions SourceCompleteSerial.model_exists.
Print Assumptions SourceCompleteSerial.no_false_constant.
Print Assumptions SourceCompleteSerial.checker.
