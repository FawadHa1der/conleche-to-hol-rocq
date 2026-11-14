(** Pointwise physical output observations recover exactly the finite
    natural-byte pool slice consumed by name interning. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes AguaLFrontOutputNaturals.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes AguaLFrontOutputNaturals.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPoolReadList.
Lemma list_from_indices {A}(d:A)(values:list A) : map(fun n=>nth n values d)(seq 0(List.length values))=values.
Proof.
  induction values as[|a values IH];[reflexivity|].
  cbn[List.length seq map nth];rewrite <-seq_shift,map_map;cbn[nth];f_equal;exact IH.
Qed.
Local Opaque word byte U W add.
Theorem pool_read_list m offset count values : U count=Z.of_nat(List.length values) ->
  (forall n,(n<List.length values)%nat -> poolRead m(add offset(W(Z.of_nat n)))=nth n values(W 0)) ->
  namePoolBytes m offset count=outputNaturals values.
Proof.
  intros Count Read;unfold namePoolBytes;rewrite Count,Nat2Z.id.
  transitivity(map(fun n=>Z.to_nat(U(nth n values(W 0))))(seq 0(List.length values))).
  - apply map_ext_in;intros n Inside;apply in_seq in Inside;rewrite Read by lia;reflexivity.
  - rewrite <-(map_map (fun n=>nth n values(W 0))(fun w=>Z.to_nat(U w))),list_from_indices;reflexivity.
Qed.
Print Assumptions pool_read_list.
End AguaLFrontPoolReadList.
