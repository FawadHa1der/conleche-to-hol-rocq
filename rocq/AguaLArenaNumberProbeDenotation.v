(** A successful full-width numeric-name probe reads the actual stored row
    and recursively interprets its prefix; no assumed name decoder is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaProbeIndexBounds AguaLArenaPairFind
  AguaLArenaNameGraph AguaLArenaNameGraphView AguaLArenaNameDenotation AguaLArenaNameNumberRelation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaProbeIndexBounds AguaLArenaPairFind
  AguaLArenaNameGraph AguaLArenaNameGraphView AguaLArenaNameDenotation AguaLArenaNameNumberRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberProbeDenotation.
Local Opaque U W.
Theorem number_hit_denotes graph m t pre num parent i : U t<2 -> U i<nodeCapacity (constructorSchema CNum) ->
  NameNumberTier m t (numRows (nameRowsAt graph (U t))) ->
  find pairEq (numRows (nameRowsAt graph (U t))) (pre,num)=Some (decode (makeHandle (constructorSchema CNum) t i)) ->
  ((U t =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre parent ->
  NameDenotes graph (makeHandle (constructorSchema CNum) t i) (NameNum parent (Z.to_nat (U num))).
Proof.
  intros T I [_ [_ [_ [_ [_ [Back _]]]]]] Found Open Parent.
  pose proof (Back (pre,num) _ Found) as Row.
  assert (Index:index (@decode NameKind (makeHandle (constructorSchema CNum) t i))=U i).
  { exact (proj2 (proj2 (proj2 (decoded_narrow_fields NameKind (W 2) t i eq_refl T I)))). }
  rewrite Index in Row; apply denotes_num with (p:=pre) (n:=num); [|exact Parent].
  change (nameView graph (narrowWord (W 2) t i)=Some (NodeNum pre num)).
  rewrite name_view_narrow by assumption || reflexivity.
  change (option_map (fun key : word*word=>NodeNum (fst key) (snd key))
    (nth_error (nodes (numRows (nameRowsAt graph (U t)))) (Z.to_nat (U i)))=Some (NodeNum pre num)).
  now rewrite Row.
Qed.
Theorem number_probe_denotes graph m t pre num parent i j d : U t<2 ->
  NameNumberTier m t (numRows (nameRowsAt graph (U t))) -> TierLayout (constructorSchema CNum) m t ->
  nameNumberProbe m t pre num=[W 1;i;j;d] ->
  ((U t =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre parent ->
  NameDenotes graph (makeHandle (constructorSchema CNum) t i) (NameNum parent (Z.to_nat (U num))).
Proof.
  intros T Rel Layout Probe Open Parent.
  assert (Index:U i<nodeCapacity (constructorSchema CNum)).
  { eapply (fun H=>proj2 H); eapply store_probe_hit_index_bounds; [exact Rel|exact Layout|exact Probe]. }
  exact (number_hit_denotes graph m t pre num parent i T Index Rel
    (name_number_probe_hit m t _ pre num i j d Rel Layout Probe) Open Parent).
Qed.
Print Assumptions number_probe_denotes.
End AguaLArenaNumberProbeDenotation.
