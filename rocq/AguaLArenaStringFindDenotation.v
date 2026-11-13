(** Actual string-name finder hits preserve the caller and denote the
    recursively decoded prefix extended by the complete raw physical component. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameStringHash AguaLArenaNamePoolBytes AguaLArenaStringReadCode AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameStringRelation
  AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindInvoke AguaLArenaStringProbeDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameStringHash AguaLArenaNamePoolBytes AguaLArenaStringReadCode AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameStringRelation
  AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindInvoke AguaLArenaStringProbeDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringFindDenotation.
Local Opaque U W.
Theorem string_find_denotes graph p name matchName eqName fuel state tier pre o l parent i j d final : U tier<2 ->
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactNameStringMatch eqName) ->
  lookup p name=Some (exactStringFind matchName) -> NameStringTier (heap state) tier (strRows (nameRowsAt graph (U tier))) ->
  TierLayout (constructorSchema CStr) (heap state) tier ->
  ((U tier =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre parent ->
  invoke p (exec p fuel) name [tier;pre;o;l;nameStringHash pre (namePoolBytes (heap state) o l)] state=Ok ([W 1;i;j;d],final) ->
  final=state /\ NameDenotes graph (makeHandle (constructorSchema CStr) tier i) (NameStr parent (namePoolBytes (heap state) o l)).
Proof.
  intros Tier Eq Match Lookup Rel Layout Open Parent Run.
  destruct (string_find_invoke p name matchName eqName fuel state tier pre o l (nameStringHash pre (namePoolBytes (heap state) o l)) [W 1;i;j;d] final Eq Match Lookup Run)
    as [Probe [State Nonempty]].
  split; [exact State|].
  exact (string_probe_denotes graph (heap state) tier pre o l parent i j d Tier Rel Layout (eq_sym Probe) Open Parent).
Qed.
Print Assumptions string_find_denotes.
End AguaLArenaStringFindDenotation.
