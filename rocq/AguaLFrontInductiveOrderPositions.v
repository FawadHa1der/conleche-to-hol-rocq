(** Source positions in the flattened constructor-name vector. These exact
    finite-list identities justify the actual nested loops' global index. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaLFrontInductiveNestedSource.
Import ListNotations AguaLFrontInductiveNestedSource.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderPositions.
Definition listedStart{A}(listed:list(list A))index:=List.length(List.concat(firstn index listed)).
Lemma listed_split{A}(listed:list(list A))index names:nth_error listed index=Some names->
 List.concat listed=List.concat(firstn index listed)++names++List.concat(skipn(S index)listed).
Proof.
 intro Found;rewrite <-(firstn_skipn index listed)at 1;rewrite concat_app.
 rewrite(suffix_current _ listed index names Found);reflexivity.
Qed.
Theorem listed_name_at{A}(listed:list(list A))index names ordinal value:
 nth_error listed index=Some names->nth_error names ordinal=Some value->
 nth_error(List.concat listed)(listedStart listed index+ordinal)=Some value.
Proof.
 intros Names Value;rewrite(listed_split listed index names Names);unfold listedStart.
 rewrite nth_error_app2 by lia;replace(List.length(List.concat(firstn index listed))+ordinal-List.length(List.concat(firstn index listed)))with ordinal by lia.
 rewrite nth_error_app1;[exact Value|apply nth_error_Some;rewrite Value;discriminate].
Qed.
Theorem listed_position_bound{A}(listed:list(list A))index names ordinal:
 nth_error listed index=Some names->ordinal<List.length names->listedStart listed index+ordinal<List.length(List.concat listed).
Proof.
 intros Names Inside;rewrite(listed_split listed index names Names);unfold listedStart;rewrite !length_app;lia.
Qed.
Lemma firstn_next{A}(listed:list A)index value:nth_error listed index=Some value->firstn(S index)listed=firstn index listed++[value].
Proof.
 revert index;induction listed as[|head tail IH];intros[|index]Found;cbn[nth_error firstn]in Found|-*;try discriminate.
 - injection Found as <-;reflexivity.
 - change(head::firstn(S index)tail=head::(firstn index tail++[value])).
   rewrite(IH index Found);reflexivity.
Qed.
Theorem listed_next_start{A}(listed:list(list A))index names:nth_error listed index=Some names->
 listedStart listed(S index)=listedStart listed index+List.length names.
Proof.
 intro Found;unfold listedStart;rewrite(firstn_next listed index names Found),concat_app,length_app;cbn[List.concat];rewrite app_nil_r;reflexivity.
Qed.
End AguaLFrontInductiveOrderPositions.
Print Assumptions AguaLFrontInductiveOrderPositions.listed_name_at.
