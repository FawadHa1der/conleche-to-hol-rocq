(** Successful actual intern_ls calls satisfy the capacity-checked table
    operation. The strict insertion bound is derived from the checked result
    store and its one-row extension, not supplied as another premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListReadModel AguaLArenaPoolReadback
 AguaLArenaUniverseListInternModel AguaLArenaUniverseListCheckedModel
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerFrontUniverseListIntern.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListReadModel AguaLArenaPoolReadback
 AguaLArenaUniverseListInternModel AguaLArenaUniverseListCheckedModel.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLInternLsCheckedOperation.

Lemma column_bounds m on persistent scratch:UniverseListColumns m on persistent scratch->
 UniverseListSizeBounds persistent scratch.
Proof.
 intros[[_[_[[_[P RestP]][[_[S RestS]]Rest]]]]Columns].
 split;[exact P|exact S].
Qed.

Theorem loaded on persistent scratch fuel s offset length values final:
 UniverseListColumns(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 exists value h persistent' scratch',values=[value] /\decode value=h /\
 universeListInternChecked(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)on persistent scratch=Some(h,persistent',scratch') /\
 UniverseListColumns(heap final)on persistent' scratch'.
Proof.
 Local Opaque U W universeListInternModel.
 intros Store Run.
 destruct(checker_intern_ls_storage fuel s offset length on persistent scratch values final Store Run)
 as[Locals[value[Values Model]]].
 pose proof(bounded_result_checked(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)on persistent scratch)as Checked.
 destruct(universeListInternModel(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)on persistent scratch)as[[h persistent']scratch'].
 destruct Model as[Decoded After].
 exists value,h,persistent',scratch';split;[exact Values|split;[exact Decoded|split;[|exact After]]].
 apply Checked;exact(column_bounds _ _ _ _ After).
Qed.
End AguaLInternLsCheckedOperation.
Print Assumptions AguaLInternLsCheckedOperation.column_bounds.
Print Assumptions AguaLInternLsCheckedOperation.loaded.
