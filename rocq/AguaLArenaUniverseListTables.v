(** Typed list tables use ConRon's LIdx keys and full LDer records. Their
    physical projection preserves keys, handles and the hasParam column.
    As in upstream LsR and LpColRel, the abstract mixHash field is retained
    in LDer but is not equated to the physical FNV fingerprint. This module
    does not yet compute LsStore.derOfView or define the full AState. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaTableMap
 AguaLArenaColumns AguaLArenaLevelMetadataEquations AguaLArenaUniverseListGraph
 AguaLArenaUniverseListRecord AguaLArenaUniverseListKeys.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaTableMap
 AguaLArenaColumns AguaLArenaLevelMetadataEquations AguaLArenaUniverseListGraph
 AguaLArenaUniverseListRecord AguaLArenaUniverseListKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListTables.

Record LDer := LevelDerived {levelHash:word;levelHasParameter:bool}.
Definition defaultLDer := LevelDerived(W 0)false.
Definition LsTables := table LsNodeView(handle LevelsKind)LDer.
Definition hpWord d := boolWord(levelHasParameter d).
Definition lsTableWords (tb:LsTables) : universeListRows :=
 tableMap LsNodeView(list word)(handle LevelsKind)LDer word lsWords hpWord tb.

Theorem ls_table_words_empty:
 lsTableWords(empty LsNodeView(handle LevelsKind)LDer)=empty(list word)(handle LevelsKind)word.
Proof. reflexivity. Qed.

Theorem ls_table_words_find tb key:
 find universeListEq(lsTableWords tb)(lsWords key)=find levelListEq tb key.
Proof. unfold lsTableWords;apply table_map_find;intros x y;reflexivity. Qed.

Theorem ls_table_words_push tb key d h:
 lsTableWords(push levelListEq tb key d h)=
 push universeListEq(lsTableWords tb)(lsWords key)(hpWord d)h.
Proof. unfold lsTableWords;apply table_map_push;intros x y;reflexivity. Qed.

Theorem ls_table_words_nodes tb:
 nodes(lsTableWords tb)=map lsWords(nodes tb).
Proof. reflexivity. Qed.

Theorem ls_table_words_derived tb:
 derived(lsTableWords tb)=map hpWord(derived tb).
Proof. reflexivity. Qed.

Theorem ls_table_words_entries tb:
 entries(lsTableWords tb)=map(fun entry=>(lsWords(fst entry),snd entry))(entries tb).
Proof. reflexivity. Qed.

Theorem ls_table_words_nodes_length tb:
 List.length(nodes(lsTableWords tb))=List.length(nodes tb).
Proof. unfold lsTableWords;apply table_map_nodes_length. Qed.

Theorem ls_table_words_derived_length tb:
 List.length(derived(lsTableWords tb))=List.length(derived tb).
Proof. unfold lsTableWords;apply table_map_derived_length. Qed.

Theorem ls_table_words_node tb i:
 nth_error(nodes(lsTableWords tb))i=option_map lsWords(nth_error(nodes tb)i).
Proof. unfold lsTableWords;apply table_map_node. Qed.

Theorem ls_table_words_derived_row tb i:
 nth_error(derived(lsTableWords tb))i=option_map hpWord(nth_error(derived tb)i).
Proof. unfold lsTableWords;apply table_map_derived_row. Qed.

Theorem ls_table_words_derived_at tb i:
 derivedAt(list word)(handle LevelsKind)word(W 0)(lsTableWords tb)i=
 hpWord(derivedAt LsNodeView(handle LevelsKind)LDer defaultLDer tb i).
Proof.
 unfold derivedAt,lsTableWords.
 change(nth i(derived(tableMap LsNodeView(list word)(handle LevelsKind)LDer word lsWords hpWord tb))
  (hpWord defaultLDer)=hpWord(nth i(derived tb)defaultLDer)).
 apply table_map_derived_at.
Qed.

Theorem ls_table_words_derived_aligned tb:
 List.length(derived(lsTableWords tb))=List.length(nodes(lsTableWords tb))<->
 List.length(derived tb)=List.length(nodes tb).
Proof. rewrite ls_table_words_derived_length,ls_table_words_nodes_length;reflexivity. Qed.

End AguaLArenaUniverseListTables.
Print Assumptions AguaLArenaUniverseListTables.ls_table_words_find.
Print Assumptions AguaLArenaUniverseListTables.ls_table_words_push.
Print Assumptions AguaLArenaUniverseListTables.ls_table_words_derived_at.
Print Assumptions AguaLArenaUniverseListTables.ls_table_words_derived_aligned.
