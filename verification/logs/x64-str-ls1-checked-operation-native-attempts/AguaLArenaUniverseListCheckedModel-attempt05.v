(** The guarded list-table projection of upstream Monad.internLsNode.
    Persistent lookup precedes the optional scratch lookup. Capacity is tested
    only on a miss, at the selected insertion tier. None denotes exhaustion.
    This projection keeps physical word keys and metadata; it is not yet the
    full abstract AState operation or its LDer/handle representation theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListInternModel.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListCheckedModel.

Definition universeListFindModel key (on:bool) (persistent scratch:universeListRows) :=
 match find universeListEq persistent key with
 | Some h=>Some h
 | None=>if on then find universeListEq scratch key else None
 end.

Definition universeListInternChecked key metadata on (persistent scratch:universeListRows) :=
 match universeListFindModel key on persistent scratch with
 | Some h=>Some(h,persistent,scratch)
 | None=>if Z.of_nat(List.length(nodes(if on then scratch else persistent)))<?67108864
   then Some(universeListInternModel key metadata on persistent scratch) else None
 end.

Definition UniverseListSizeBounds (persistent scratch:universeListRows) :=
 Z.of_nat(List.length(nodes persistent))<=67108864 /\
 Z.of_nat(List.length(nodes scratch))<=67108864.

Theorem persistent_hit key metadata on persistent scratch h:
 find universeListEq persistent key=Some h->
 universeListInternChecked key metadata on persistent scratch=Some(h,persistent,scratch).
Proof. intro Hit;unfold universeListInternChecked,universeListFindModel;rewrite Hit;reflexivity. Qed.

Theorem scratch_hit key metadata persistent scratch h:
 find universeListEq persistent key=None->find universeListEq scratch key=Some h->
 universeListInternChecked key metadata true persistent scratch=Some(h,persistent,scratch).
Proof. intros Miss Hit;unfold universeListInternChecked,universeListFindModel;rewrite Miss,Hit;reflexivity. Qed.

Theorem full_miss key metadata on persistent scratch:
 universeListFindModel key on persistent scratch=None->
 67108864<=Z.of_nat(List.length(nodes(if on then scratch else persistent)))->
 universeListInternChecked key metadata on persistent scratch=None.
Proof.
 intros Miss Full;unfold universeListInternChecked;rewrite Miss.
 assert(Guard:(Z.of_nat(List.length(nodes(if on then scratch else persistent)))<?67108864)=false)
  by(apply Z.ltb_ge;exact Full).
 rewrite Guard;reflexivity.
Qed.

Theorem bounded_result_checked key metadata on persistent scratch:
 let '(h,persistent',scratch'):=universeListInternModel key metadata on persistent scratch in
 UniverseListSizeBounds persistent' scratch'->
 universeListInternChecked key metadata on persistent scratch=Some(h,persistent',scratch').
Proof.
 Local Opaque U W.
 unfold universeListInternModel,universeListInternChecked,universeListFindModel.
 destruct(find universeListEq persistent key)as[h|]eqn:Persistent;[intros _;reflexivity|].
 destruct on;[destruct(find universeListEq scratch key)as[h|]eqn:Scratch;[intros _;reflexivity|]|];
 intros Bounds;unfold UniverseListSizeBounds in Bounds;destruct Bounds as[P S];
 cbn[push nodes]in P,S.
 - rewrite List.length_app in S;cbn[List.length]in S.
   assert(Guard:(Z.of_nat(List.length(nodes scratch))<?67108864)=true)by(apply Z.ltb_lt;lia).
   rewrite Guard;unfold universeListInternModel;rewrite Persistent,Scratch;reflexivity.
 - rewrite List.length_app in P;cbn[List.length]in P.
   assert(Guard:(Z.of_nat(List.length(nodes persistent))<?67108864)=true)by(apply Z.ltb_lt;lia).
   rewrite Guard;unfold universeListInternModel;rewrite Persistent;reflexivity.
Qed.
End AguaLArenaUniverseListCheckedModel.
Print Assumptions AguaLArenaUniverseListCheckedModel.persistent_hit.
Print Assumptions AguaLArenaUniverseListCheckedModel.scratch_hit.
Print Assumptions AguaLArenaUniverseListCheckedModel.full_miss.
Print Assumptions AguaLArenaUniverseListCheckedModel.bounded_result_checked.
