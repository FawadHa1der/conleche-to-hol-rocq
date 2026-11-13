(** The actual dense frontier insertion preserves the complete ID relation.
    Its prefix increment is proved not to wrap from the real packed capacity. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory AguaLArenaSlots
  AguaLArenaMemoLayout AguaLFrontDense AguaLFrontIdPut AguaLFrontIdBinding AguaLFrontTableRelation
  AguaLFrontTableWriteFrame AguaLFrontTableOverwrite.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory AguaLArenaSlots
  AguaLArenaMemoLayout AguaLFrontDense AguaLFrontIdPut AguaLFrontIdBinding AguaLFrontTableRelation
  AguaLFrontTableWriteFrame AguaLFrontTableOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableAppend.
Local Opaque U W.
Theorem front_table_append array counter schema m table i value :
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat -> memoControl schema<>counter ->
  FrontTableRelation array counter schema m table -> i=readWord m (tier0 1) counter -> U value<4294967296 ->
  (U i/2 <? Z.of_nat (List.length (words m (tier0 array))))=true ->
  FrontTableRelation array counter schema (frontIdAppend m array counter i value) (bindFront table i value).
Proof.
  intros Ctl Array MemoCtl Stamp [Size Control Prefix Dense [sparse [Sparse Agreement]]] Frontier Fits Half.
  assert (Room:U i+1<=2*Z.of_nat (List.length (words m (tier0 array)))).
  { apply Z.ltb_lt in Half;pose proof (Z.div_mod (U i) 2 ltac:(lia));pose proof (Z.mod_pos_bound (U i) 2 ltac:(lia));lia. }
  assert (Increment:U (add i (W 1))=U i+1).
  { rewrite add_unsigned,one_unsigned,Z.mod_small;[reflexivity|pose proof (U_range i);unfold wordModulus;change (2^63) with 9223372036854775808 in Size;lia]. }
  assert (Counter:readWord (frontIdAppend m array counter i value) (tier0 1) counter=add i (W 1)).
  { apply front_id_append_prefix;unfold bound;rewrite front_half_size;apply Z.ltb_lt;exact Control. }
  assert (Sizes:forall a,List.length (words (frontIdAppend m array counter i value) a)=List.length (words m a)).
  { intro a;unfold frontIdAppend;rewrite size_set64,front_half_size;reflexivity. }
  constructor.
  - rewrite Sizes;exact Size.
  - rewrite Sizes;exact Control.
  - rewrite Counter,Increment,Sizes;exact Room.
  - intros j Bound;rewrite Counter,Increment in Bound;unfold bindFront;destruct (eqb j i) eqn:Same.
    + apply eqb_spec in Same;subst j;rewrite front_id_append_read;[exact (conj eq_refl Fits)|exact Ctl|exact Fits|exact Half].
    + apply eqb_false in Same;rewrite front_id_append_other by congruence.
      apply Dense;rewrite <-Frontier.
      assert (Different:U j<>U i) by (intro Equal;apply Same,U_injective;exact Equal);lia.
  - exists sparse;split.
    + unfold frontIdAppend;apply front_sparse_framed with (m:=set32 m (tier0 array) i value).
      * apply front_counter_memo_frame;assumption.
      * apply front_sparse_framed with (m:=m);[apply front_half_memo_frame;assumption|exact Sparse].
    + intros j Beyond;rewrite Counter,Increment in Beyond.
      assert (Different:j<>i) by (intro Equal;rewrite Equal in Beyond;lia).
      unfold bindFront;rewrite (proj2 (eqb_false _ _) Different);apply Agreement;rewrite <-Frontier;lia.
Qed.
Theorem front_table_append_call p fuel name array counter schema findName putName state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat -> memoControl schema<>counter ->
  FrontTableRelation array counter schema (heap state) table -> i=readWord (heap state) (tier0 1) counter ->
  U (evalBin BShr i (W 1))<U (len64 (heap state) (tier0 array)) -> U value<4294967296 ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation array counter schema (heap final) (bindFront table i value).
Proof.
  intros Lookup Ctl Array MemoCtl Stamp Relation Frontier Room Fits Run.
  destruct (front_id_put_append_invoke p fuel name array counter findName putName state i value values final Lookup Frontier Room Run)
    as [Values [Locals [Memory [Half Control]]]].
  split;[exact Values|split;[exact Locals|rewrite Memory;apply front_table_append;assumption]].
Qed.
Print Assumptions front_table_append_call.
End AguaLFrontTableAppend.
