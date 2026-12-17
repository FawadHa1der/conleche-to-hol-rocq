(** Each new persistent row was inserted with scratch
    disabled. A successful finite name read at that call therefore
    gives a persistent chain, including every recursive parent.
    No name graph is assumed for the handoff or worker heap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaHandle AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax
  AguaLIwReset AguaLPendingVisits AguaLPendingDriver AguaLPendingKeyValues
  AguaLPendingParamStartChain AguaLPendingParamStartSources
  AguaLPendingParamStartIntern AguaLPendingParamStartTrace
  AguaLPendingParamStartVisit AguaLPendingParamFlow.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaHandle AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax
  AguaLIwReset AguaLPendingVisits AguaLPendingParamStartChain.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartRead.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque W U add mul decode readWord count field X64Words.eqb.
Lemma persistent_tree m fuel h n :
  readWord m (tier0 1) (W 1) = W 0 ->
  denoteMemoryName m fuel h = Some n -> Chain m h.
Proof.
  intro Flag. revert h n. induction fuel as [|k IH];intros h n Read;[discriminate|].
  cbn [denoteMemoryName] in Read. unfold physicalNameView in Read. cbv zeta in Read.
  rewrite Flag,X64Words.eqb_refl in Read.
  destruct (U h <? hmodulus) eqn:Small;[|discriminate Read]. apply Z.ltb_lt in Small.
  destruct (isWide (@decode NameKind h)) eqn:Shape;
    cbn [negb andb] in Read;[discriminate Read|].
  destruct (tier (@decode NameKind h) =? 0) eqn:Tier;
    cbn [orb] in Read;[|discriminate Read].
  apply Z.eqb_eq in Tier. rewrite Tier in Read.
  set (i := W (index (@decode NameKind h))) in Read. unfold physicalNameNode in Read.
  destruct (tag (@decode NameKind h) =? 0) eqn:A.
  - apply Z.eqb_eq in A.
    destruct (U i <? U (count (constructorSchema CAnon) m (W 0))) eqn:Live;
      [|discriminate Read]. apply Z.ltb_lt in Live.
    exact (anonymous m h i (conj Small (conj Shape (conj Tier (conj A (conj eq_refl Live)))))).
  - destruct (tag (@decode NameKind h) =? 1) eqn:B.
    + apply Z.eqb_eq in B.
      destruct (U i <? U (count (constructorSchema CStr) m (W 0))) eqn:Live;
        [|discriminate Read]. apply Z.ltb_lt in Live.
      apply (string_node m h i (conj Small (conj Shape (conj Tier (conj B (conj eq_refl Live)))))).
      cbn [option_map] in Read.
      destruct (denoteMemoryName m k (field (constructorSchema CStr) m (W 0) i (W 0)))
        as [parent|] eqn:Prev;[|discriminate Read]. exact (IH _ _ Prev).
    + destruct (tag (@decode NameKind h) =? 2) eqn:C;[|discriminate Read].
      apply Z.eqb_eq in C.
      destruct (U i <? U (count (constructorSchema CNum) m (W 0))) eqn:Live;
        [|discriminate Read]. apply Z.ltb_lt in Live.
      apply (number_node m h i (conj Small (conj Shape (conj Tier (conj C (conj eq_refl Live)))))).
      cbn [option_map] in Read.
      destruct (denoteMemoryName m k (field (constructorSchema CNum) m (W 0) i (W 0)))
        as [parent|] eqn:Prev;[|discriminate Read]. exact (IH _ _ Prev).
Qed.
Lemma persistent m h : readWord m (tier0 1) (W 1) = W 0 ->
  AguaLPendingKeyValues.Named m h -> Chain m h.
Proof.
  intros Flag (fuel & n & Read). unfold denoteMemorySyntaxName in Read.
  destruct (denoteMemoryName m fuel h) as [name|] eqn:Tree;[|discriminate Read].
  exact (persistent_tree _ _ _ _ Flag Tree).
Qed.

Definition Reads input pins := forall owner k m key,
  AguaLPendingParamStartSources.Produced input pins owner k m key ->
  AguaLPendingParamStartTrace.Inserted input pins owner k key m ->
  AguaLPendingKeyValues.Named m key.
Lemma disabled input pins owner k key m :
  AguaLPendingParamStartTrace.Inserted input pins owner k key m ->
  readWord m (tier0 1) (W 1) = W 0.
Proof.
  intros (outputs & args & s & replies & t & i & Path & Same & Args & Run & Range & Written).
  subst m. exact (proj2 (proj2 (AguaLPendingParamStartIntern.intern _ _ _ _ _ Run) i Range)).
Qed.
Theorem inserts input pins : Reads input pins -> AguaLPendingParamStartTrace.Inserts input pins.
Proof.
  intros Known owner k m key Source Row.
  exact (persistent m key (disabled _ _ _ _ _ _ Row) (Known _ _ _ _ Source Row)).
Qed.
Theorem visit input pins m count last j pc v g k s t :
  Reads input pins -> AguaLPendingDriver.Handoff input pins m count ->
  Visit m count last j pc v g k s t ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)).
Proof.
  intros Known Hand Event.
  exact (AguaLPendingParamStartVisit.visit m count last j pc v g k s t
    (AguaLPendingParamStartTrace.handoff input pins (inserts _ _ Known) m count Hand) Event).
Qed.
End AguaLPendingParamStartRead.
