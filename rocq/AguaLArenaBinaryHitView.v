(** Existing max/imax hits read the actual stored child pair. The raw live
    index bound ensures the decoded handle cannot hide a fixed-width wrap. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaGrowHash
  AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelDenotation AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryFreshDenotation.
Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaGrowHash
  AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelDenotation AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryHitView.
Definition BinaryTier graph imax m t :=
  let schema:=constructorSchema (binaryConstructor imax) in
  PairTier word LevelKind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair m t
    (binaryRows (levelRowsAt graph (U t)) imax).
Local Opaque U W.
Theorem binary_hit_view graph imax m t i a b : U t<2 -> U i<nodeCapacity (constructorSchema (binaryConstructor imax)) ->
  BinaryTier graph imax m t ->
  find pairEq (binaryRows (levelRowsAt graph (U t)) imax) (a,b)=
    Some (decode (makeHandle (constructorSchema (binaryConstructor imax)) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  exists d,levelView graph (makeHandle (constructorSchema (binaryConstructor imax)) t i)=Some (binaryNode imax a b,d).
Proof.
  intros T I [_ [_ [_ [_ [_ [Back _]]]]]] Found Open.
  pose proof (Back (a,b) _ Found) as Row.
  assert (Index:index (@decode LevelKind (makeHandle (constructorSchema (binaryConstructor imax)) t i))=U i).
  { destruct imax;
      [exact (proj2 (proj2 (proj2 (decoded_narrow_fields LevelKind (W 3) t i eq_refl T I))))|
       exact (proj2 (proj2 (proj2 (decoded_narrow_fields LevelKind (W 2) t i eq_refl T I))))]. }
  rewrite Index in Row; destruct imax; cbn [binaryRows] in Row.
  - change (exists d,levelView graph (narrowWord (W 3) t i)=Some (NodeIMax a b,d)).
    rewrite level_view_narrow by assumption || reflexivity.
    exists (derivedAt (word*word) (handle LevelKind) word (W 0) (imaxRows (levelRowsAt graph (U t))) (Z.to_nat (U i))).
    change (option_map (fun uv=>(NodeIMax (fst uv) (snd uv),derivedAt (word*word) (handle LevelKind) word (W 0)
      (imaxRows (levelRowsAt graph (U t))) (Z.to_nat (U i))))
      (List.nth_error (nodes (imaxRows (levelRowsAt graph (U t)))) (Z.to_nat (U i)))=
      Some (NodeIMax a b,derivedAt (word*word) (handle LevelKind) word (W 0)
        (imaxRows (levelRowsAt graph (U t))) (Z.to_nat (U i)))).
    now rewrite Row.
  - change (exists d,levelView graph (narrowWord (W 2) t i)=Some (NodeMax a b,d)).
    rewrite level_view_narrow by assumption || reflexivity.
    exists (derivedAt (word*word) (handle LevelKind) word (W 0) (maxRows (levelRowsAt graph (U t))) (Z.to_nat (U i))).
    change (option_map (fun uv=>(NodeMax (fst uv) (snd uv),derivedAt (word*word) (handle LevelKind) word (W 0)
      (maxRows (levelRowsAt graph (U t))) (Z.to_nat (U i))))
      (List.nth_error (nodes (maxRows (levelRowsAt graph (U t)))) (Z.to_nat (U i)))=
      Some (NodeMax a b,derivedAt (word*word) (handle LevelKind) word (W 0)
        (maxRows (levelRowsAt graph (U t))) (Z.to_nat (U i)))).
    now rewrite Row.
Qed.
Theorem binary_hit_denotes N names graph imax m t i a b left right :
  U t<2 -> U i<nodeCapacity (constructorSchema (binaryConstructor imax)) -> BinaryTier graph imax m t ->
  find pairEq (binaryRows (levelRowsAt graph (U t)) imax) (a,b)=
    Some (decode (makeHandle (constructorSchema (binaryConstructor imax)) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  LevelDenotes N names graph (makeHandle (constructorSchema (binaryConstructor imax)) t i) (binaryTree N imax left right).
Proof.
  intros T I Rel Found Open A B; destruct (binary_hit_view graph imax m t i a b T I Rel Found Open) as [d View].
  destruct imax; [eapply denotes_imax|eapply denotes_max]; eassumption.
Qed.
Print Assumptions binary_hit_denotes.
End AguaLArenaBinaryHitView.
