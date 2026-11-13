(** Natural-ID specialization of the actual duplicate check. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoFindCode AguaLFrontIdFresh AguaLFrontTableFresh AguaLFrontNatIds.
Import ListNotations X64Words AguaL AguaLArenaMemoFindCode AguaLFrontIdFresh AguaLFrontTableFresh AguaLFrontNatIds.
Unset Implicit Arguments.
Module AguaLFrontNatFresh.
Theorem front_nat_fresh p fuel name array counter schema findName s i values final table :
  lookup p name=Some (exactFrontIdFresh counter findName) -> lookup p findName=Some (exactMemoFind schema) ->
  FrontNatTable array counter schema (heap s) table ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) -> values=[W 0] /\ final=s /\ table (wordId i)=None.
Proof. intros Fresh Find Relation Run;exact (front_table_fresh p fuel name array counter schema findName s i values final
  (fun k=>table (wordId k)) Fresh Find Relation Run). Qed.
Theorem front_nat_fresh_index p fuel name array counter schema findName s index values final table :
  lookup p name=Some (exactFrontIdFresh counter findName) -> lookup p findName=Some (exactMemoFind schema) ->
  FrontNatTable array counter schema (heap s) table -> Z.of_nat index<wordModulus ->
  invoke p (exec p fuel) name [W (Z.of_nat index)] s=Ok(values,final) -> values=[W 0] /\ final=s /\ table index=None.
Proof.
  intros Fresh Find Relation Range Run;pose proof (front_nat_fresh p fuel name array counter schema findName s
    (W (Z.of_nat index)) values final table Fresh Find Relation Run) as Result.
  rewrite word_id_of_nat in Result by exact Range;exact Result.
Qed.
Print Assumptions front_nat_fresh_index.
End AguaLFrontNatFresh.
