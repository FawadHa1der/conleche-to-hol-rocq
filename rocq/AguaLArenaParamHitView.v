(** An existing parameter lookup denotes its actual stored name. The raw
    index bound prevents the decoded handle from hiding a word-width wrap. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaRelation AguaLArenaWordFind AguaLArenaGrowHash
  AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelDenotation.
Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaRelation AguaLArenaWordFind AguaLArenaGrowHash
  AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamHitView.
Local Opaque U W.
Theorem param_hit_view graph m t i key : U t<2 -> U i<nodeCapacity (constructorSchema CParam) ->
  WordTier word LevelKind (constructorSchema CParam) fnvWord m t (paramRows (levelRowsAt graph (U t))) ->
  find eqb (paramRows (levelRowsAt graph (U t))) key=Some (decode (makeHandle (constructorSchema CParam) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  exists d,levelView graph (makeHandle (constructorSchema CParam) t i)=Some (NodeParam key,d).
Proof.
  intros T I [_ [_ [_ [_ [_ [Back _]]]]]] Found Open.
  pose proof (Back key _ Found) as Row.
  assert (Index:index (@decode LevelKind (makeHandle (constructorSchema CParam) t i))=U i).
  { change (index (@decode LevelKind (narrowWord (W 4) t i))=U i).
    exact (proj2 (proj2 (proj2 (decoded_narrow_fields LevelKind (W 4) t i eq_refl T I)))). }
  rewrite Index in Row.
  change (exists d,levelView graph (narrowWord (W 4) t i)=Some (NodeParam key,d)).
  rewrite level_view_narrow by assumption || reflexivity.
  exists (W 1).
  change (option_map (fun u=>(NodeParam u,W 1))
    (List.nth_error (nodes (paramRows (levelRowsAt graph (U t)))) (Z.to_nat (U i)))=Some (NodeParam key,W 1)).
  now rewrite Row.
Qed.
Theorem param_hit_denotes N names graph m t i key name : U t<2 -> U i<nodeCapacity (constructorSchema CParam) ->
  WordTier word LevelKind (constructorSchema CParam) fnvWord m t (paramRows (levelRowsAt graph (U t))) ->
  find eqb (paramRows (levelRowsAt graph (U t))) key=Some (decode (makeHandle (constructorSchema CParam) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true -> names key=Some name ->
  LevelDenotes N names graph (makeHandle (constructorSchema CParam) t i) (TreeParam name).
Proof.
  intros T I Rel Found Open Name; destruct (param_hit_view graph m t i key T I Rel Found Open) as [d View].
  eapply denotes_param; eassumption.
Qed.
Print Assumptions param_hit_denotes.
End AguaLArenaParamHitView.
