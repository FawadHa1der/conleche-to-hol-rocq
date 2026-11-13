(** Complete constructor footprints for actual record append and full slot
    growth, including controls, pool, byte arrays, globals and array lengths. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations AguaLArenaGrowthFrame AguaLArenaWholeGrowthFrame AguaLArenaGrowOriginalModel.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations AguaLArenaGrowthFrame AguaLArenaWholeGrowthFrame AguaLArenaGrowOriginalModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedAppend.
Local Opaque U W.
Theorem append_constructor_frame c m t vs j i q : U t<2 ->
  ConstructorFrame c m (appendRecord (constructorSchema c) m t vs j i q).
Proof.
  intro T;constructor.
  - intros a RA SA Ctl;apply append_array_frame;try exact Ctl;
      intro Eq;apply (f_equal arr) in Eq;cbn [tierA arr] in Eq;congruence.
  - intros x Zero One;rewrite append_control by (try exact T;apply constructor_schema_wf).
    assert (Different:add (countAddress (constructorSchema c)) t<>x).
    { destruct (tier_small_cases t T) as [-> | ->];[rewrite add_zero|];congruence. }
    rewrite (proj2 (eqb_false _ _) Different);reflexivity.
  - intros;apply append_bytes.
  - intros;apply append_globals.
  - intros;apply append_size.
Qed.
Theorem growth_constructor_frame c m mf t : GrowthFrame (tierA (slotArray (constructorSchema c)) t) m mf ->
  ConstructorFrame c m mf.
Proof.
  intro Frame;constructor.
  - intros a RA SA Ctl;apply (growth_words _ _ _ Frame);intro Eq;apply (f_equal arr) in Eq;
      cbn [tierA arr] in Eq;congruence.
  - intros x Zero One;unfold readWord;rewrite (growth_words _ _ _ Frame);
      [reflexivity|pose proof (schema_slots_control (constructorSchema c) t (constructor_schema_wf c));congruence].
  - apply (growth_bytes _ _ _ Frame).
  - apply (growth_globals _ _ _ Frame).
  - apply (growth_sizes _ _ _ Frame).
Qed.
Theorem grow_constructor_frame c m mf t kind : growModel (slotArray (constructorSchema c)) kind t m=Some mf ->
  ConstructorFrame c m mf.
Proof. intro Run;apply growth_constructor_frame with (t:=t);apply grow_model_frame with (kind:=kind);exact Run. Qed.
Print Assumptions append_constructor_frame.
Print Assumptions grow_constructor_frame.
End AguaLArenaProtectedAppend.
