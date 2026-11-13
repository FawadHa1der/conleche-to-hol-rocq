(** Actual anonymous-name table probe hits denote anonymous names. The probe's live index bound
    prevents a truncated handle from masquerading as a valid stored row. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLArenaNameGraph AguaLArenaNameGraphView AguaLArenaNameDenotation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLArenaNameGraph AguaLArenaNameGraphView AguaLArenaNameDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonProbeDenotation.
Local Opaque U W.
Theorem anon_hit_denotes graph m t i : U t<2 -> U i<nodeCapacity (constructorSchema CAnon) ->
  NullaryTier unit word NameKind (constructorSchema CAnon) m t (anonRows (nameRowsAt graph (U t))) ->
  find (fun _ _=>true) (anonRows (nameRowsAt graph (U t))) tt=
    Some (decode (makeHandle (constructorSchema CAnon) t i)) ->
  ((U t =? 0) || nameScratchOpen graph)=true ->
  NameDenotes graph (makeHandle (constructorSchema CAnon) t i) NameAnon.
Proof.
  intros T I [_ [_ [_ [_ [_ [Back _]]]]]] Found Open.
  pose proof (Back tt _ Found) as Row.
  assert (Index:index (@decode NameKind (makeHandle (constructorSchema CAnon) t i))=U i).
  { exact (proj2 (proj2 (proj2 (decoded_narrow_fields NameKind (W 0) t i eq_refl T I)))). }
  rewrite Index in Row; apply denotes_anon.
  change (nameView graph (narrowWord (W 0) t i)=Some NodeAnon).
  rewrite name_view_narrow by assumption || reflexivity.
  change (option_map (fun _ : unit=>NodeAnon)
    (nth_error (nodes (anonRows (nameRowsAt graph (U t)))) (Z.to_nat (U i)))=Some NodeAnon).
  now rewrite Row.
Qed.
Theorem anon_probe_denotes graph m t i j d : U t<2 ->
  NullaryTier unit word NameKind (constructorSchema CAnon) m t (anonRows (nameRowsAt graph (U t))) ->
  TierLayout (constructorSchema CAnon) m t ->
  storeProbe (constructorSchema CAnon) m t (fun _=>true) true (W 0) nullaryHash=[W 1;i;j;d] ->
  find (fun _ _=>true) (anonRows (nameRowsAt graph (U t))) tt=
    Some (decode (makeHandle (constructorSchema CAnon) t i)) ->
  ((U t =? 0) || nameScratchOpen graph)=true ->
  NameDenotes graph (makeHandle (constructorSchema CAnon) t i) NameAnon.
Proof.
  intros T Rel Layout Probe Found Open.
  assert (Index:U i<nodeCapacity (constructorSchema CAnon)).
  { exact (proj2 (store_probe_hit_index_bounds unit word NameKind (constructorSchema CAnon) (fun _ _=>true)
      (fun _ _ _ _=>True) (fun _ _ _=>nullaryHash) (fun _ _ _ key=>key=W 0) m t
      (anonRows (nameRowsAt graph (U t))) (fun _=>true) true (W 0) nullaryHash i j d Rel Layout Probe)). }
  exact (anon_hit_denotes graph m t i T Index Rel Found Open).
Qed.
Print Assumptions anon_probe_denotes.
End AguaLArenaAnonProbeDenotation.
