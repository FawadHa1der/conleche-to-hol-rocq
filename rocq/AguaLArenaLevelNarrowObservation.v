(** Physical level-column observations for each of the five actual level
    constructors. Scratch openness and each count bound remain explicit. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandleWords
  AguaLArenaHandleNarrowRead AguaLArenaHandleTagTable AguaLArenaLevelColumnCode.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandleWords
  AguaLArenaHandleNarrowRead AguaLArenaHandleTagTable AguaLArenaLevelColumnCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelNarrowObservation.
Definition levelTierOpen m t :=
  eqb t (W 0) || negb (eqb (readWord m (tier0 1) (W 1)) (W 0)).
Theorem level_narrow_observation m g t i : U g<16 -> U t<2 -> U i<67108864 ->
  levelHasParam arenaTagTable m (narrowWord g t i)=
  if levelTierOpen m t then
    if eqb g (W 4) then
      if U i <? U (readWord m (tier0 1) (add (W 14) t)) then W 1 else W 0
    else if eqb g (W 1) then levelColumnAt m t i (W 6) 55
    else if eqb g (W 2) then levelColumnAt m t i (W 10) 56
    else if eqb g (W 3) then levelColumnAt m t i (W 12) 57 else W 0
  else W 0.
Proof.
  intros G T I; unfold levelHasParam.
  rewrite narrow_tier_reader,narrow_tag_reader,narrow_index_reader,narrow_general_reader
    by assumption; reflexivity.
Qed.
Local Opaque U W add.
Theorem level_zero_observation m t i : U t<2 -> U i<67108864 ->
  levelHasParam arenaTagTable m (narrowWord (W 0) t i)=W 0.
Proof.
  intros T I; rewrite level_narrow_observation by (try assumption; reflexivity).
  destruct (levelTierOpen m t); reflexivity.
Qed.
Theorem level_param_observation m t i : U t<2 -> U i<67108864 ->
  levelTierOpen m t=true -> U i<U (readWord m (tier0 1) (add (W 14) t)) ->
  levelHasParam arenaTagTable m (narrowWord (W 4) t i)=W 1.
Proof.
  intros T I Open Bound; rewrite level_narrow_observation by (try assumption; reflexivity).
  rewrite Open; change ((if U i <? U (readWord m (tier0 1) (add (W 14) t)) then W 1 else W 0)=W 1).
  now rewrite (proj2 (Z.ltb_lt _ _) Bound).
Qed.
Theorem level_succ_observation m t i : U t<2 -> U i<67108864 ->
  levelTierOpen m t=true -> U i<U (readWord m (tier0 1) (add (W 6) t)) ->
  levelHasParam arenaTagTable m (narrowWord (W 1) t i)=readWord m (tierA 55 t) i.
Proof.
  intros T I Open Bound; rewrite level_narrow_observation by (try assumption; reflexivity).
  rewrite Open; change (levelColumnAt m t i (W 6) 55=readWord m (tierA 55 t) i).
  unfold levelColumnAt; now rewrite (proj2 (Z.ltb_lt _ _) Bound).
Qed.
Theorem level_max_observation m t i : U t<2 -> U i<67108864 ->
  levelTierOpen m t=true -> U i<U (readWord m (tier0 1) (add (W 10) t)) ->
  levelHasParam arenaTagTable m (narrowWord (W 2) t i)=readWord m (tierA 56 t) i.
Proof.
  intros T I Open Bound; rewrite level_narrow_observation by (try assumption; reflexivity).
  rewrite Open; change (levelColumnAt m t i (W 10) 56=readWord m (tierA 56 t) i).
  unfold levelColumnAt; now rewrite (proj2 (Z.ltb_lt _ _) Bound).
Qed.
Theorem level_imax_observation m t i : U t<2 -> U i<67108864 ->
  levelTierOpen m t=true -> U i<U (readWord m (tier0 1) (add (W 12) t)) ->
  levelHasParam arenaTagTable m (narrowWord (W 3) t i)=readWord m (tierA 57 t) i.
Proof.
  intros T I Open Bound; rewrite level_narrow_observation by (try assumption; reflexivity).
  rewrite Open; change (levelColumnAt m t i (W 12) 57=readWord m (tierA 57 t) i).
  unfold levelColumnAt; now rewrite (proj2 (Z.ltb_lt _ _) Bound).
Qed.
Print Assumptions level_narrow_observation.
Print Assumptions level_param_observation.
End AguaLArenaLevelNarrowObservation.
