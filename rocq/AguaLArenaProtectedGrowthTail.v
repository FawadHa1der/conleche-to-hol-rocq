(** The real optional fingerprint-growth command has the whole constructor
    footprint, for any source-local shift and return register. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Unset Implicit Arguments.
Module AguaLArenaProtectedGrowthTail.
Local Opaque U W.
Theorem growth_tail_protected p fuel c shift index cond s r final :
  TierLayout (constructorSchema c) (heap s) (locals s 0) ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF shift) (growCode (slotArray (constructorSchema c)) Fingerprint)) Skip)
    (Return [Var index])) s=Ok (r,final) -> ConstructorFrame c (heap s) (heap final).
Proof.
  intros Layout Run;cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond;cbn [bind] in Run;[|discriminate].
  destruct test;cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF shift) (growCode (slotArray (constructorSchema c)) Fingerprint)) s)
      as [[signal mid]|err] eqn:Growth;cbn [bind] in Run;[|discriminate].
    change (exec p (Datatypes.S fuel) (mapS (lvF shift) (growCode (slotArray (constructorSchema c)) Fingerprint)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF shift) (constructorSchema c) Fingerprint s signal mid
      (lv_injective shift) (constructor_schema_wf c) Layout Growth) as [Signal [Model Frame]];subst signal.
    cbn [bind step evalArgs evalE] in Run;injection Run as Result State;subst r final.
    apply grow_constructor_frame with (t:=locals s 0) (kind:=Fingerprint);exact Model.
  - cbn [step evalArgs evalE bind] in Run;injection Run as Result State;subst r final;apply store_frame_refl.
Qed.
Print Assumptions growth_tail_protected.
End AguaLArenaProtectedGrowthTail.
