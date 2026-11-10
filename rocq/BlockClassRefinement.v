(** Successful recursor-class checks refine with their core operations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  LevelCompare ResultRefinement BlockStageRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module BlockClassRefinement.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck ResultRefinement.
Local Opaque UniverseCompare.isEquiv UniverseCompare.isEquivList.
Theorem maps:forall A B(f g:A->Result B),(forall a,Refines(f a)(g a))->forall xs,
  Refines(resultMapM f xs)(resultMapM g xs).
Proof. intros A B f g hf xs;induction xs;cbn[resultMapM];[apply reflexive|];apply bind_refines;[apply hf|intro];apply bind_refines;[exact IHxs|intro;apply reflexive]. Qed.
Section Operations.
Variables(o o':CheckerOps).
Hypothesis ops:OpsRefines o o'.
Theorem params:forall env d absM pfvs xs ys,
  Refines(targetParamsDefEq o env d absM pfvs xs ys)(targetParamsDefEq o' env d absM pfvs xs ys).
Proof. intros env d absM pfvs xs;induction xs;intros[|y ys];cbn[targetParamsDefEq];steps. Qed.
Theorem class_match:forall env p tys pfvs us ds vs es,
  Refines(targetClassMatch o env p tys pfvs us ds vs es)(targetClassMatch o' env p tys pfvs us ds vs es).
Proof. intros;unfold targetClassMatch;destruct(UniverseCompare.isEquivList us vs)as[[]|];try apply reflexive;apply params. Qed.
Theorem normals:forall env p tys pfvs us ds ctors es,
  Refines(targetMajorNfs o env p tys pfvs us ds ctors es)(targetMajorNfs o' env p tys pfvs us ds ctors es).
Proof.
  intros env p tys pfvs us ds ctors es;induction es;cbn[targetMajorNfs];[apply reflexive|].
  apply bind_refines;[exact IHes|intro];destruct(existsb _ _);[apply bind_refines;[apply class_match|intro;apply reflexive]|apply reflexive].
Qed.
Theorem pin_types:forall env d xs,Refines(targetPinTys o env d xs)(targetPinTys o' env d xs).
Proof. intros env d xs;induction xs;cbn[targetPinTys];steps. Qed.
Theorem pins:forall env d m,Refines(targetMajorPins o env d m)(targetMajorPins o' env d m).
Proof. intros;unfold targetMajorPins;destruct(majorMember m);[apply reflexive|];apply bind_refines;[apply pin_types|intro];steps. Qed.
Theorem majors:forall env p ctors pfvs keys,Refines(classMajors o env p ctors pfvs keys)(classMajors o' env p ctors pfvs keys).
Proof.
  intros env p ctors pfvs keys;induction keys;cbn[classMajors];[apply reflexive|].
  apply bind_refines;[apply reflexive|intro];apply bind_refines;[apply pins|intro];apply bind_refines;[exact IHkeys|intro;apply reflexive].
Qed.
Theorem classes:forall env p ps ctors,Refines(checkBlockClasses o env p ps ctors)(checkBlockClasses o' env p ps ctors).
Proof.
  intros;unfold checkBlockClasses;apply bind_refines;[apply reflexive|intro];apply bind_refines;[apply reflexive|intro];
    apply bind_refines;[apply majors|intro];steps.
Qed.
End Operations.
End BlockClassRefinement.
Print Assumptions BlockClassRefinement.classes.
