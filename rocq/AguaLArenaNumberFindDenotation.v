(** Actual numeric-name finder hits preserve the caller and denote the
    recursively decoded prefix extended by the entire unsigned numeric word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameNumberRelation
  AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberProbeDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameNumberRelation
  AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberProbeDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberFindDenotation.
Local Opaque U W.
Theorem number_find_denotes graph p name fuel state tier pre num parent i j d final : U tier<2 ->
  lookup p name=Some exactNumberFind -> NameNumberTier (heap state) tier (numRows (nameRowsAt graph (U tier))) ->
  TierLayout (constructorSchema CNum) (heap state) tier ->
  ((U tier =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre parent ->
  invoke p (exec p fuel) name [tier;pre;num;fnvPair pre num] state=Ok ([W 1;i;j;d],final) ->
  final=state /\ NameDenotes graph (makeHandle (constructorSchema CNum) tier i) (NameNum parent (Z.to_nat (U num))).
Proof.
  intros Tier Lookup Rel Layout Open Parent Run.
  destruct (number_find_invoke p name fuel state tier pre num (fnvPair pre num) [W 1;i;j;d] final Lookup Run)
    as [Probe [State Nonempty]].
  split; [exact State|].
  exact (number_probe_denotes graph (heap state) tier pre num parent i j d Tier Rel Layout (eq_sym Probe) Open Parent).
Qed.
Print Assumptions number_find_denotes.
End AguaLArenaNumberFindDenotation.
