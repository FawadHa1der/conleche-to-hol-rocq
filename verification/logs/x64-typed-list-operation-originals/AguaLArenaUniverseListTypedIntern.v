(** The typed list-table protocol of upstream internLsNode/protoRun.
    Persistent and open-scratch hits precede capacity checks; a miss appends
    only to the selected tier. The derived record is an explicit argument:
    this module proves the representation of that protocol, not that the
    argument was computed by LsStore.derOfView or that full AState is related. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListKeys
 AguaLArenaUniverseListTables AguaLArenaUniverseListInternModel AguaLArenaUniverseListCheckedModel.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListKeys
 AguaLArenaUniverseListTables AguaLArenaUniverseListInternModel AguaLArenaUniverseListCheckedModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListTypedIntern.

Definition freshListHandle (tier:Z) (count:nat) : handle LevelsKind :=
 narrow 0 tier(Z.of_nat count).

Definition typedListInternChecked (key:LsNodeView) (d:LDer) (on:bool)
 (persistent scratch:LsTables) : option(handle LevelsKind*LsTables*LsTables) :=
 match find levelListEq persistent key with
 | Some h=>Some(h,persistent,scratch)
 | None=>if on then
     match find levelListEq scratch key with
     | Some h=>Some(h,persistent,scratch)
     | None=>if Z.of_nat(List.length(nodes scratch))<?67108864 then
         let h:=freshListHandle 1(List.length(nodes scratch))in
         Some(h,persistent,push levelListEq scratch key d h)
       else None
     end
   else if Z.of_nat(List.length(nodes persistent))<?67108864 then
     let h:=freshListHandle 0(List.length(nodes persistent))in
     Some(h,push levelListEq persistent key d h,scratch)
   else None
 end.

Definition projectListInternResult (result:handle LevelsKind*LsTables*LsTables) :=
 let '(h,persistent,scratch):=result in(h,lsTableWords persistent,lsTableWords scratch).

Theorem typed_persistent_hit key d on persistent scratch h:
 find levelListEq persistent key=Some h->
 typedListInternChecked key d on persistent scratch=Some(h,persistent,scratch).
Proof. intro Hit;unfold typedListInternChecked;rewrite Hit;reflexivity. Qed.

Theorem typed_scratch_hit key d persistent scratch h:
 find levelListEq persistent key=None->find levelListEq scratch key=Some h->
 typedListInternChecked key d true persistent scratch=Some(h,persistent,scratch).
Proof. intros Miss Hit;unfold typedListInternChecked;rewrite Miss,Hit;reflexivity. Qed.

Theorem fresh_list_handle_word tier count:
 0<=tier<2->Z.of_nat count<67108864->
 @decode LevelsKind(makeHandle(constructorSchema CLevels)(W tier)(W(Z.of_nat count)))=
 freshListHandle tier count.
Proof.
 Local Opaque U W.
 intros Tier Count.
 assert(TierWord:U(W tier)=tier).
 { rewrite U_W;apply Z.mod_small;unfold wordModulus;lia. }
 assert(CountWord:U(W(Z.of_nat count))=Z.of_nat count).
 { rewrite U_W;apply Z.mod_small;unfold wordModulus;lia. }
 change(@decode LevelsKind(narrowWord(W 0)(W tier)(W(Z.of_nat count)))=
  freshListHandle tier count).
 rewrite(decode_narrow_word LevelsKind(W 0)(W tier)(W(Z.of_nat count))
  ltac:(change(0<16);lia)ltac:(rewrite TierWord;lia)ltac:(rewrite CountWord;exact Count)).
 rewrite TierWord,CountWord;change(U(W 0))with 0;reflexivity.
Qed.

Theorem typed_list_intern_checked_representation key d on persistent scratch:
 universeListInternChecked(lsWords key)(hpWord d)on(lsTableWords persistent)(lsTableWords scratch)=
 option_map projectListInternResult(typedListInternChecked key d on persistent scratch).
Proof.
 Local Opaque U W narrow.
 unfold typedListInternChecked,universeListInternChecked,universeListFindModel,universeListInternModel.
 rewrite !ls_table_words_find.
 destruct(find levelListEq persistent key)as[h|]eqn:Persistent;[reflexivity|].
 destruct on.
 - destruct(find levelListEq scratch key)as[h|]eqn:Scratch;[reflexivity|].
   rewrite !ls_table_words_nodes_length.
   destruct(Z.of_nat(List.length(nodes scratch))<?67108864)eqn:Room;[|reflexivity].
   apply Z.ltb_lt in Room;cbn[option_map projectListInternResult].
   rewrite ls_table_words_push.
   rewrite(fresh_list_handle_word 1(List.length(nodes scratch))ltac:(lia)Room);reflexivity.
 - rewrite !ls_table_words_nodes_length.
   destruct(Z.of_nat(List.length(nodes persistent))<?67108864)eqn:Room;[|reflexivity].
   apply Z.ltb_lt in Room;cbn[option_map projectListInternResult].
   rewrite ls_table_words_push.
   rewrite(fresh_list_handle_word 0(List.length(nodes persistent))ltac:(lia)Room);reflexivity.
Qed.

Theorem typed_list_intern_exhaustion key d on persistent scratch:
 universeListInternChecked(lsWords key)(hpWord d)on(lsTableWords persistent)(lsTableWords scratch)=None<->
 typedListInternChecked key d on persistent scratch=None.
Proof.
 rewrite typed_list_intern_checked_representation.
 destruct(typedListInternChecked key d on persistent scratch)as[[[h persistent']scratch']|];
 cbn[option_map projectListInternResult];split;intro Result;try discriminate;reflexivity.
Qed.

End AguaLArenaUniverseListTypedIntern.
Print Assumptions AguaLArenaUniverseListTypedIntern.typed_persistent_hit.
Print Assumptions AguaLArenaUniverseListTypedIntern.typed_scratch_hit.
Print Assumptions AguaLArenaUniverseListTypedIntern.fresh_list_handle_word.
Print Assumptions AguaLArenaUniverseListTypedIntern.typed_list_intern_checked_representation.
Print Assumptions AguaLArenaUniverseListTypedIntern.typed_list_intern_exhaustion.
