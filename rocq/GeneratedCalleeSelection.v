(** The generated graph's callee position is exactly classRecOf's first
    matching recursor. This keeps duplicate recursors of one class and
    distinguishes recursor order from class and mutual-member order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor BlockRecCheck
  ClassReadBounds GeneratedCallData.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCalleeSelection.
Import BlockRecursors GeneratedRecursorCheck.
Lemma find_map_successor:forall(p:nat->bool)xs,
  find p(map S xs)=option_map S(find(fun i=>p(S i))xs).
Proof.
  intros p xs;induction xs;[reflexivity|cbn[map find];destruct(p(S a));[reflexivity|exact IHxs]].
Qed.
Theorem find_index:forall ns t,find(fun i=>nth i ns 0=?t)(seq 0(length ns))=findNatIdx ns t.
Proof.
  induction ns as[|a ns IH];intro t;[reflexivity|].
  cbn[length seq find nth findNatIdx];destruct(a=?t);[reflexivity|].
  rewrite <-seq_shift,find_map_successor;cbn[nth];rewrite IH;reflexivity.
Qed.
Theorem selected_index:forall ns t i,findNatIdx ns t=Some i->nth_error ns i=Some t.
Proof.
  induction ns as[|a ns IH];intros t i found;[discriminate|].
  cbn[findNatIdx]in found;destruct(a=?t)eqn:equal.
  - inversion found;subst i;apply Nat.eqb_eq in equal;subst a;reflexivity.
  - destruct(findNatIdx ns t)as[j|]eqn:selected;try discriminate;inversion found;subst i;cbn[nth_error];exact(IH t j selected).
Qed.
Theorem actual:forall rd gens t name,length gens=length(readClasses rd)->
  classRecOf(readClasses rd)gens t=Some name->
  GeneratedCallData.recursor rd t<length gens /\
  nth_error(readClasses rd)(GeneratedCallData.recursor rd t)=Some t /\
  name=cv_name(nth(GeneratedCallData.recursor rd t)gens InductiveBlocks.defaultCV).
Proof.
  intros rd gens t name size called;unfold classRecOf in called;rewrite size,find_index in called.
  unfold GeneratedCallData.recursor;destruct(findNatIdx(readClasses rd)t)as[i|]eqn:found;try discriminate.
  inversion called;subst name;split;[rewrite size;exact(ClassReadBounds.findNatIdx_bound _ _ _ found)|].
  split;[exact(selected_index _ _ _ found)|reflexivity].
Qed.
End GeneratedCalleeSelection.
Print Assumptions GeneratedCalleeSelection.actual.
