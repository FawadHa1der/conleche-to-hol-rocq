(** The complete actual string-name finder returns the logical cons-table
    hit or miss for the whole raw component, including fingerprint collisions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
  AguaLArenaNameGraphAppend AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringMatch
  AguaLArenaNameStringRelation AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
  AguaLArenaNameGraphAppend AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringMatch
  AguaLArenaNameStringRelation AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindInvoke.
Unset Implicit Arguments.
Module AguaLArenaStringFindLogical.
Definition StringFindResult tier (tb:table (word*list nat) (handle NameKind) word) key values :=
  (exists i j d,values=[W 1;i;j;d] /\ find nameStrEq tb key=Some (decode (makeHandle (constructorSchema CStr) tier i))) \/
  (exists j d,values=[W 0;W 0;j;d] /\ find nameStrEq tb key=None).
Local Opaque U W nameStringHash.
Theorem string_find_correct p name matchName eqName fuel state tier tb pre o l values final :
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactNameStringMatch eqName) ->
  lookup p name=Some (exactStringFind matchName) -> NameStringTier (heap state) tier tb ->
  TierLayout (constructorSchema CStr) (heap state) tier ->
  invoke p (exec p fuel) name [tier;pre;o;l;nameStringHash pre (namePoolBytes (heap state) o l)] state=Ok (values,final) ->
  final=state /\ StringFindResult tier tb (pre,namePoolBytes (heap state) o l) values.
Proof.
  intros Eq Match Lookup Rel Layout Run.
  destruct (string_find_invoke p name matchName eqName fuel state tier pre o l
    (nameStringHash pre (namePoolBytes (heap state) o l)) values final Eq Match Lookup Run) as [Values [State Nonempty]].
  rewrite string_find_probe_hash in Values; split; [exact State|].
  pose proof (probe_outcome (words (heap state) (tierA 36 tier))
    (fun i=>nameStringMatchValue (heap state) tier i pre o l (nameStringHash pre (namePoolBytes (heap state) o l)))
    false (nameStringHash pre (namePoolBytes (heap state) o l)) (slotBase (heap state) tier) (slotCount 36 (heap state) tier)
    (slotStart 36 (heap state) tier) (home (nameStringHash pre (namePoolBytes (heap state) o l)) (slotCount 36 (heap state) tier)) (W 0)) as Outcome.
  pose proof Values as Expanded; unfold nameStringProbe,storeProbe in Expanded; cbn [constructorSchema slotArray] in Expanded.
  rewrite <-Expanded in Outcome; destruct Outcome as [Empty|[j [d [Step [Miss|Hit]]]]]; [contradiction| |].
  - destruct Miss as [Miss Free]; right; exists j,d; split; [exact Miss|].
    eapply name_string_probe_miss; [exact Rel|exact Layout|rewrite <-Values;exact Miss].
  - destruct Hit as [Hit Rest]; left; eexists; exists j,d; split; [exact Hit|].
    eapply name_string_probe_hit; [exact Rel|exact Layout|rewrite <-Values;exact Hit].
Qed.
Print Assumptions string_find_correct.
End AguaLArenaStringFindLogical.
