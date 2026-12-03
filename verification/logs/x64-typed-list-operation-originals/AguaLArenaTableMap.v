(** Representation maps for the pinned Tbl interface. Keys and derived
    records may have different physical representations; returned handles
    are retained. Lookup and insertion commute when key equality agrees. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaLArenaTable.
Import ListNotations AguaLArenaTable.
Unset Implicit Arguments.
Module AguaLArenaTableMap.

Definition mapEntries (A B I:Type) (keyMap:A->B) (xs:list(A*I)) : list(B*I) :=
 map (fun entry=>(keyMap(fst entry),snd entry)) xs.

Definition tableMap (A B I D E:Type) (keyMap:A->B) (dataMap:D->E)
 (tb:table A I D) : table B I E :=
 Table (map keyMap(nodes tb)) (map dataMap(derived tb))
  (mapEntries A B I keyMap(entries tb)).

Theorem map_entries_find A B I (keyMap:A->B) eqA eqB key xs:
 (forall x y,eqB(keyMap x)(keyMap y)=eqA x y)->
 findEntry eqB(keyMap key)(mapEntries A B I keyMap xs)=findEntry eqA key xs.
Proof.
 intro Equal;induction xs as[|[x h]rest IH];[reflexivity|].
 cbn[mapEntries map findEntry fst snd];rewrite Equal.
 destruct(eqA key x);[reflexivity|exact IH].
Qed.

Lemma map_entries_filter A B I (keyMap:A->B) eqA eqB key xs:
 (forall x y,eqB(keyMap x)(keyMap y)=eqA x y)->
 mapEntries A B I keyMap(filter(fun entry=>negb(eqA(fst entry)key))xs)=
 filter(fun entry=>negb(eqB(fst entry)(keyMap key)))(mapEntries A B I keyMap xs).
Proof.
 intro Equal;unfold mapEntries;induction xs as[|[x h]rest IH];[reflexivity|].
 cbn[filter map fst snd];rewrite Equal.
 destruct(eqA x key);cbn[negb filter map];[exact IH|now rewrite IH].
Qed.

Theorem map_entries_put A B I (keyMap:A->B) eqA eqB key h xs:
 (forall x y,eqB(keyMap x)(keyMap y)=eqA x y)->
 mapEntries A B I keyMap(putEntry eqA key h xs)=
 putEntry eqB(keyMap key)h(mapEntries A B I keyMap xs).
Proof.
 intro Equal;unfold putEntry.
 change ((keyMap key,h)::mapEntries A B I keyMap(filter(fun entry=>negb(eqA(fst entry)key))xs)=
  (keyMap key,h)::filter(fun entry=>negb(eqB(fst entry)(keyMap key)))(mapEntries A B I keyMap xs)).
 f_equal;apply map_entries_filter;exact Equal.
Qed.

Theorem table_map_empty A B I D E (keyMap:A->B) (dataMap:D->E):
 tableMap A B I D E keyMap dataMap(empty A I D)=empty B I E.
Proof. reflexivity. Qed.

Theorem table_map_find A B I D E (keyMap:A->B) (dataMap:D->E) eqA eqB tb key:
 (forall x y,eqB(keyMap x)(keyMap y)=eqA x y)->
 find eqB(tableMap A B I D E keyMap dataMap tb)(keyMap key)=find eqA tb key.
Proof.
 intro Equal;unfold find,tableMap;cbn[entries].
 apply map_entries_find;exact Equal.
Qed.

Theorem table_map_push A B I D E (keyMap:A->B) (dataMap:D->E) eqA eqB tb key d h:
 (forall x y,eqB(keyMap x)(keyMap y)=eqA x y)->
 tableMap A B I D E keyMap dataMap(push eqA tb key d h)=
 push eqB(tableMap A B I D E keyMap dataMap tb)(keyMap key)(dataMap d)h.
Proof.
 intro Equal;unfold tableMap;cbn[push nodes derived entries].
 rewrite !map_app;cbn[map].
 rewrite(map_entries_put A B I keyMap eqA eqB key h(entries tb)Equal);reflexivity.
Qed.

Theorem table_map_nodes_length A B I D E (keyMap:A->B) (dataMap:D->E) tb:
 List.length(nodes(tableMap A B I D E keyMap dataMap tb))=List.length(nodes tb).
Proof. unfold tableMap;cbn[nodes];apply map_length. Qed.

Theorem table_map_derived_length A B I D E (keyMap:A->B) (dataMap:D->E) tb:
 List.length(derived(tableMap A B I D E keyMap dataMap tb))=List.length(derived tb).
Proof. unfold tableMap;cbn[derived];apply map_length. Qed.

Theorem table_map_node A B I D E (keyMap:A->B) (dataMap:D->E) tb i:
 nth_error(nodes(tableMap A B I D E keyMap dataMap tb))i=
 option_map keyMap(nth_error(nodes tb)i).
Proof. unfold tableMap;cbn[nodes];apply nth_error_map. Qed.

Theorem table_map_derived_row A B I D E (keyMap:A->B) (dataMap:D->E) tb i:
 nth_error(derived(tableMap A B I D E keyMap dataMap tb))i=
 option_map dataMap(nth_error(derived tb)i).
Proof. unfold tableMap;cbn[derived];apply nth_error_map. Qed.

Lemma mapped_nth A B (f:A->B) xs fallback i:
 nth i(map f xs)(f fallback)=f(nth i xs fallback).
Proof.
 revert xs;induction i as[|i IH];intros[|x xs];cbn[nth map];try reflexivity.
 apply IH.
Qed.

Theorem table_map_derived_at A B I D E (keyMap:A->B) (dataMap:D->E) tb fallback i:
 nth i(derived(tableMap A B I D E keyMap dataMap tb))(dataMap fallback)=
 dataMap(nth i(derived tb)fallback).
Proof. unfold tableMap;cbn[derived];apply mapped_nth. Qed.

End AguaLArenaTableMap.
Print Assumptions AguaLArenaTableMap.table_map_find.
Print Assumptions AguaLArenaTableMap.table_map_push.
Print Assumptions AguaLArenaTableMap.table_map_derived_at.
