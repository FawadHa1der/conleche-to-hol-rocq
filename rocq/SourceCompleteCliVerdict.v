(** A zero verdict for an actual verified checked-input CLI report reaches
    the constructed foundation. Help is excluded by the checked-input
    constructor, rather than by assuming that every zero exit is an accept. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
 HoleAcc NatWfChecks SourceCliReport SourceDriverReport SourceCliVerdict SourceCompleteCliReport.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteCliVerdict.
Local Opaque SourceCliReport.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable pins:list NatWfChecks.NatWfChecks.PinSet.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem checked_zero argv hardware inputs missing hash file stride jobs mark report:
 SourceCliReport.run argv hardware pins inputs missing hash=
 Some(SourceCliReport.Checked file ModeVerified stride jobs mark report)->
 SourceCliVerdict.code(SourceCliReport.Checked file ModeVerified stride jobs mark report)=Some 0->
 exists n out,report=SourceDriverReport.Checked n(inr out) /\ In file argv /\ inhabited(Model out) /\
 (forall ci,In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Run Zero;destruct(SourceCliVerdict.checked_zero report Zero)as[n[out Equal]];subst report.
 destruct(SourceCompleteCliReport.accepted C M H pins OccChoice TupleExt TreeMeta argv hardware inputs missing hash file stride jobs mark n out Run)as[File[ModelExists Count]].
 exists n,out;split;[reflexivity|split;[exact File|split;[exact ModelExists|]]].
 intros ci;apply(SourceCompleteCliReport.no_false_constant C M H pins OccChoice TupleExt TreeMeta argv hardware inputs missing hash file stride jobs mark n out ci Run).
Qed.
End Foundation.
End SourceCompleteCliVerdict.
Print Assumptions SourceCompleteCliVerdict.checked_zero.
