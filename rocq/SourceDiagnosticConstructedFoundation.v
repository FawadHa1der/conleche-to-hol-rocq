(** The computed logical parallel installer and typed monitored checker
    reach the constructed primitive foundation. Primitive set laws, choice,
    tuple extensionality and tree metatheory remain explicit parameters. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive.
From ConLeche Require Import SetTheory.
From ConLeche Require Import CoreBridge.
From ConLeche Require Import Access.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import EnvExtend.
From ConLeche Require Import HoleAcc.
From ConLeche Require Import NatWfChecks.
From ConLeche Require Import SourceCapableFoundation.
From ConLeche Require Import SourceDiagnosticFoundation.
From ConLeche Require Import SourceDiagnosticConstructedChecks.
From ConLeche Require Import SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticConstructedFoundation.
Local Opaque SourceDiagnosticConstructedChecks.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts jobs stride t0 choices trace report env:0<parts->
 Runs(SourceDiagnosticConstructedChecks.run mode pins ds hash parts jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Run;pose proof(SourceDiagnosticConstructedChecks.accepted mode pins ds hash parts jobs stride t0 choices trace report env Parts Run)as Checked.
 split.
 - exact(SourceDiagnosticFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta ds env Checked).
 - intro ci;exact(SourceDiagnosticFoundation.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta ds env ci Checked).
Qed.
End Foundation.
End SourceDiagnosticConstructedFoundation.
Print Assumptions SourceDiagnosticConstructedFoundation.accepted.
