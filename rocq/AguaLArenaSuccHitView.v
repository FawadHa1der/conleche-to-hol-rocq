(** An existing successor lookup denotes its actual stored child. The raw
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
Module AguaLArenaSuccHitView.
Local Opaque U W.
Theorem succ_hit_view graph m t i key : U t<2 -> U i<nodeCapacity (constructorSchema CSucc) ->
  WordTier word LevelKind (constructorSchema CSucc) fnvWord m t (succRows (levelRowsAt graph (U t))) ->
  find eqb (succRows (levelRowsAt graph (U t))) key=Some (decode (makeHandle (constructorSchema CSucc) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  exists d,levelView graph (makeHandle (constructorSchema CSucc) t i)=Some (NodeSucc key,d).
Proof.
  intros T I [_ [_ [_ [_ [_ [Back _]]]]]] Found Open.
  pose proof (Back key _ Found) as Row.
  assert (Index:index (@decode LevelKind (makeHandle (constructorSchema CSucc) t i))=U i).
  { change (index (@decode LevelKind (narrowWord (W 1) t i))=U i).
    exact (proj2 (proj2 (proj2 (decoded_narrow_fields LevelKind (W 1) t i eq_refl T I)))). }
  rewrite Index in Row.
  change (exists d,levelView graph (narrowWord (W 1) t i)=Some (NodeSucc key,d)).
  rewrite level_view_narrow by assumption || reflexivity.
  exists (derivedAt word (handle LevelKind) word (W 0) (succRows (levelRowsAt graph (U t))) (Z.to_nat (U i))).
  change (option_map (fun u=>(NodeSucc u,derivedAt word (handle LevelKind) word (W 0)
    (succRows (levelRowsAt graph (U t))) (Z.to_nat (U i))))
    (List.nth_error (nodes (succRows (levelRowsAt graph (U t)))) (Z.to_nat (U i)))=
    Some (NodeSucc key,derivedAt word (handle LevelKind) word (W 0)
      (succRows (levelRowsAt graph (U t))) (Z.to_nat (U i)))).
  now rewrite Row.
Qed.
Theorem succ_hit_denotes N names graph m t i key child : U t<2 -> U i<nodeCapacity (constructorSchema CSucc) ->
  WordTier word LevelKind (constructorSchema CSucc) fnvWord m t (succRows (levelRowsAt graph (U t))) ->
  find eqb (succRows (levelRowsAt graph (U t))) key=Some (decode (makeHandle (constructorSchema CSucc) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true -> LevelDenotes N names graph key child ->
  LevelDenotes N names graph (makeHandle (constructorSchema CSucc) t i) (TreeSucc child).
Proof.
  intros T I Rel Found Open Child; destruct (succ_hit_view graph m t i key T I Rel Found Open) as [d View].
  eapply denotes_succ; eassumption.
Qed.
Print Assumptions succ_hit_denotes.
End AguaLArenaSuccHitView.
