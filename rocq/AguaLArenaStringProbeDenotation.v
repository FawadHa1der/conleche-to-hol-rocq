(** A successful whole-component string-name probe reads the actual stored row
    and recursively interprets its prefix; no assumed name decoder is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaProbeIndexBounds AguaLArenaNameGraphAppend
  AguaLArenaNameGraph AguaLArenaNamePoolBytes AguaLArenaNameGraphView AguaLArenaNameDenotation AguaLArenaNameStringRelation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaProbeIndexBounds AguaLArenaNameGraphAppend
  AguaLArenaNameGraph AguaLArenaNamePoolBytes AguaLArenaNameGraphView AguaLArenaNameDenotation AguaLArenaNameStringRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringProbeDenotation.
Local Opaque U W.
Theorem string_hit_denotes graph m t pre o l parent i : U t<2 -> U i<nodeCapacity (constructorSchema CStr) ->
  NameStringTier m t (strRows (nameRowsAt graph (U t))) ->
  find nameStrEq (strRows (nameRowsAt graph (U t))) (pre,namePoolBytes m o l)=Some (decode (makeHandle (constructorSchema CStr) t i)) ->
  ((U t =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre parent ->
  NameDenotes graph (makeHandle (constructorSchema CStr) t i) (NameStr parent (namePoolBytes m o l)).
Proof.
  intros T I [_ [_ [_ [_ [_ [Back _]]]]]] Found Open Parent.
  pose proof (Back (pre,namePoolBytes m o l) _ Found) as Row.
  assert (Index:index (@decode NameKind (makeHandle (constructorSchema CStr) t i))=U i).
  { exact (proj2 (proj2 (proj2 (decoded_narrow_fields NameKind (W 1) t i eq_refl T I)))). }
  rewrite Index in Row; apply denotes_str with (p:=pre); [|exact Parent].
  change (nameView graph (narrowWord (W 1) t i)=Some (NodeStr pre (namePoolBytes m o l))).
  rewrite name_view_narrow by assumption || reflexivity.
  change (option_map (fun key : word*list nat=>NodeStr (fst key) (snd key))
    (nth_error (nodes (strRows (nameRowsAt graph (U t)))) (Z.to_nat (U i)))=Some (NodeStr pre (namePoolBytes m o l))).
  now rewrite Row.
Qed.
Theorem string_probe_denotes graph m t pre o l parent i j d : U t<2 ->
  NameStringTier m t (strRows (nameRowsAt graph (U t))) -> TierLayout (constructorSchema CStr) m t ->
  nameStringProbe m t pre o l=[W 1;i;j;d] ->
  ((U t =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre parent ->
  NameDenotes graph (makeHandle (constructorSchema CStr) t i) (NameStr parent (namePoolBytes m o l)).
Proof.
  intros T Rel Layout Probe Open Parent.
  assert (Index:U i<nodeCapacity (constructorSchema CStr)).
  { eapply (fun H=>proj2 H); eapply store_probe_hit_index_bounds; [exact Rel|exact Layout|exact Probe]. }
  exact (string_hit_denotes graph m t pre o l parent i T Index Rel
    (name_string_probe_hit m t _ pre o l i j d Rel Layout Probe) Open Parent).
Qed.
Print Assumptions string_probe_denotes.
End AguaLArenaStringProbeDenotation.
