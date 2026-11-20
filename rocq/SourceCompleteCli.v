(** A checked-input outcome of the actual verified CLI configuration,
    consumed by the concrete normal checking lanes, has the constructed
    foundation model. Help/usage are distinct from checked-input acceptance.
    Physical file/process/IO execution remains a separate boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 SourceCliRun SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteCli.
Local Opaque SourceCliRun.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable pins:list NatWfChecks.NatWfChecks.PinSet.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model_exists argv hardware inputs missing hash file stride jobs mark out:
 SourceCliRun.run argv hardware pins inputs missing hash=
 Some(SourceCliRun.Checked file ModeVerified stride jobs mark(inr out))->inhabited(Model out).
Proof.
 intro Accepted;pose proof(SourceCliRun.checked argv hardware pins inputs missing hash file ModeVerified stride jobs mark out Accepted)as Checked.
 exact(SourceCompleteFast.model_exists C M H ModeVerified pins eq_refl OccChoice TupleExt TreeMeta(inputs file)out Checked).
Qed.
Theorem no_false_constant argv hardware inputs missing hash file stride jobs mark out ci:
 SourceCliRun.run argv hardware pins inputs missing hash=
 Some(SourceCliRun.Checked file ModeVerified stride jobs mark(inr out))->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intro Accepted;pose proof(SourceCliRun.checked argv hardware pins inputs missing hash file ModeVerified stride jobs mark out Accepted)as Checked.
 apply(SourceCompleteFast.no_false_constant C M H ModeVerified pins eq_refl OccChoice TupleExt TreeMeta(inputs file)out ci Checked).
Qed.
Theorem checker argv hardware inputs missing hash file stride jobs mark out:
 SourceCliRun.run argv hardware pins inputs missing hash=
 Some(SourceCliRun.Checked file ModeVerified stride jobs mark(inr out))->exists model:EnvModel out,
 forall phi mode fuel,verifiedChecks mode=true->CachedSound.Sound out model phi mode(CachedExecutable.knot mode(SourceIndex.make out)fuel).
Proof.
 intro Accepted;pose proof(SourceCliRun.checked argv hardware pins inputs missing hash file ModeVerified stride jobs mark out Accepted)as Checked.
 exact(SourceCompleteFast.checker C M H ModeVerified pins eq_refl OccChoice TupleExt TreeMeta(inputs file)out Checked).
Qed.
End Foundation.
End SourceCompleteCli.
Print Assumptions SourceCompleteCli.model_exists.
Print Assumptions SourceCompleteCli.no_false_constant.
Print Assumptions SourceCompleteCli.checker.
