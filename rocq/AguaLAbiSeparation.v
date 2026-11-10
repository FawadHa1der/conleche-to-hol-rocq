(** Array separation in the actual initial ABI partition. The only external
    premises are the caller's buffer/region geometry. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiRelative AguaLAbiArraySlots.
Import AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative AguaLAbiArraySlots.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiSeparation.
Theorem abi_word_disjoint t base input inputLength pins pinLength p q x : abiTabOk t=true ->
  2<=p -> p<nb t+nw t -> 2<=q -> q<nb t+nw t -> p<>q ->
  InWordArray (abiLayout t base input inputLength pins pinLength) p x ->
  ~InWordArray (abiLayout t base input inputLength pins pinLength) q x.
Proof.
  intros Check LP UP LQ UQ Other P Q.
  destruct (@abi_word_locations t base input inputLength pins pinLength p x Check LP UP P)
    as [[NP [IP SP]]|[cp [RP TP]]];
  destruct (@abi_word_locations t base input inputLength pins pinLength q x Check LQ UQ Q)
    as [[NQ [IQ SQ]]|[cq [RQ TQ]]].
  - apply Other; eapply slot_unique; eassumption.
  - pose proof (@slot_unique base p 0 x SP (@table_fragment_slot t base x TQ)); lia.
  - pose proof (@slot_unique base 0 q x (@table_fragment_slot t base x TP) SQ); lia.
  - apply Other; rewrite (@relative_position_last t p cp Check UP RP),(@relative_position_last t q cq Check UQ RQ); reflexivity.
Qed.
Theorem abi_array_locations t base input inputLength pins pinLength p x : abiTabOk t=true -> p<nb t+nw t ->
  InArray (abiLayout t base input inputLength pins pinLength) p x ->
  (p=0 /\ input<=x<input+inputLength) \/ (p=1 /\ pins<=x<pins+pinLength) \/
  (2<=p /\ InWordArray (abiLayout t base input inputLength pins pinLength) p x).
Proof.
  intros Check Bound At; destruct (@abi_table_checked t Check) as [NB _].
  destruct p as [|[|p]].
  - left; split; [reflexivity|]. unfold InArray in At; cbn [abiLayout arrayAddress arraySize layoutTable] in At.
    unfold width in At; rewrite NB in At; cbn in At; lia.
  - right; left; split; [reflexivity|]. unfold InArray in At; cbn [abiLayout arrayAddress arraySize layoutTable] in At.
    unfold width in At; rewrite NB in At; cbn in At; lia.
  - right; right; split; [lia|].
    apply (proj2 (@word_array_iff (abiLayout t base input inputLength pins pinLength) (Datatypes.S (Datatypes.S p)) x
      ltac:(cbn [abiLayout layoutTable]; lia))); exact At.
Qed.
Theorem abi_word_inside_region t base regionLength input inputLength pins pinLength p x : abiTabOk t=true ->
  AbiGeom t base regionLength input inputLength pins pinLength -> 2<=p -> p<nb t+nw t ->
  InWordArray (abiLayout t base input inputLength pins pinLength) p x -> base<=x<base+regionLength.
Proof.
  intros Check Geometry Lower Upper At; pose proof (@abi_word_region t base input inputLength pins pinLength p x Check Lower Upper At).
  destruct Geometry; lia.
Qed.
Theorem abi_arrays_disjoint t base regionLength input inputLength pins pinLength p q x : abiTabOk t=true ->
  AbiGeom t base regionLength input inputLength pins pinLength -> p<nb t+nw t -> q<nb t+nw t -> p<>q ->
  InArray (abiLayout t base input inputLength pins pinLength) p x ->
  ~InArray (abiLayout t base input inputLength pins pinLength) q x.
Proof.
  intros Check Geometry UP UQ Other P Q.
  pose proof (@abi_word_inside_region t base regionLength input inputLength pins pinLength) as Inside.
  destruct (@abi_array_locations t base input inputLength pins pinLength p x Check UP P)
    as [[-> PInput]|[[-> PPins]|[LP PWord]]];
  destruct (@abi_array_locations t base input inputLength pins pinLength q x Check UQ Q)
    as [[-> QInput]|[[-> QPins]|[LQ QWord]]]; try (exfalso; apply Other; reflexivity).
  - destruct Geometry as [_ _ _ _ _ _ Disjoint]; exact (Disjoint x PInput QPins).
  - pose proof (Inside q x Check Geometry LQ UQ QWord) as Region.
    destruct Geometry as [_ _ _ _ Separate _ _]; specialize (Separate x PInput); lia.
  - destruct Geometry as [_ _ _ _ _ _ Disjoint]; exact (Disjoint x QInput PPins).
  - pose proof (Inside q x Check Geometry LQ UQ QWord) as Region.
    destruct Geometry as [_ _ _ _ _ Separate _]; specialize (Separate x PPins); lia.
  - pose proof (Inside p x Check Geometry LP UP PWord) as Region.
    destruct Geometry as [_ _ _ _ Separate _ _]; specialize (Separate x QInput); lia.
  - pose proof (Inside p x Check Geometry LP UP PWord) as Region.
    destruct Geometry as [_ _ _ _ _ Separate _]; specialize (Separate x QPins); lia.
  - exact (@abi_word_disjoint t base input inputLength pins pinLength p q x Check LP UP LQ UQ Other PWord QWord).
Qed.
Print Assumptions abi_arrays_disjoint.
End AguaLAbiSeparation.
