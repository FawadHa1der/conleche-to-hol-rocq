(** All calls to aux_rule_fire occur below check_block_tail_rec.
    Propagate the established active scratch cursor through exactly
    the three additional owners, including the recursive one. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLProtectedControlCell AguaLPendingSliceScratch AguaLPendingTempListAfterTier
  AguaLPendingTempListAfterHigh AguaLPendingSlicePoolTier.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLProtectedControlCell AguaLPendingTempListAfterTier.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartTier.
Local Notation P := AguaCheckerSourceProgram.

Definition selected f := existsb (String.eqb f)
  ["cons_block_recs_tf";"tgt_stored_rules";"aux_rule_fire"].
Definition enclosing f := selected f || String.eqb f "check_block_tail_rec".
Fixpoint locked c := match c with
  | Seq a b | Ite _ a b => locked a && locked b
  | While _ a => locked a
  | Call _ f _ => negb (selected f)
  | _ => true
  end.
Definition policy (p : program) :=
  forallb (fun d => enclosing (fst d) || locked (body (snd d))) p.
Lemma check : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : policy p = true -> forall name fd,
  lookup p name = Some fd -> enclosing name = true \/ locked (body fd) = true.
Proof.
  induction p as [|[f code] rest IH];intros Check name fd Find;[discriminate|].
  cbn [policy forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name f) eqn:Eqn.
  - injection Find as Eq. subst fd. apply String.eqb_eq in Eqn. subst name.
    apply orb_true_iff in Head. exact Head.
  - exact (IH Tail _ _ Find).
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke.
Lemma caller fuel initial owner k c s : site fuel initial owner k c s ->
  enclosing owner = true \/ locked c = true.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - exact (found _ check _ _ Lookup).
  - destruct IH as [Yes|Both];[left;exact Yes|right]. cbn [locked] in Both.
    exact (proj1 (proj1 (andb_true_iff _ _) Both)).
  - destruct IH as [Yes|Both];[left;exact Yes|right]. cbn [locked] in Both.
    exact (proj2 (proj1 (andb_true_iff _ _) Both)).
  - destruct IH as [Yes|Both];[left;exact Yes|right]. cbn [locked] in Both.
    apply andb_true_iff in Both as [A B]. destruct b;assumption.
  - exact IH.
  - exact IH.
  - exact (found _ check _ _ Lookup).
Qed.

Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Inside := AguaLPendingTempListAfterHigh.Inside.
Theorem reached owner k c s : At owner k c s -> selected owner = true -> Inside owner c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - destruct (IH Pick) as [Direct [Good Open]].
    unfold flag_safe in Good. cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
    exact (conj Direct (conj A Open)).
  - destruct (IH Pick) as [Direct [Good Open]].
    unfold flag_safe in Good. cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
    exact (conj Direct (conj B (AguaLPendingTempListAfterHigh.preserve input pins owner k c s mid
      (@First _ _ _ _ _ _ _ _ _ Parent) (conj Direct (conj A Open)) Prefix))).
  - destruct (IH Pick) as [Direct [Good Open]].
    unfold flag_safe in Good. cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
    split;[exact Direct|]. split;[destruct b;[exact A|exact B]|exact Open].
  - exact (IH Pick).
  - pose proof (IH Pick) as Good.
    exact (conj (proj1 Good) (conj (proj1 (proj2 Good))
      (AguaLPendingTempListAfterHigh.preserve input pins owner k c s mid
        (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) Good Prefix))).
  - assert (Prior : Inside owner (Call outputs name args) s).
    { destruct (caller _ _ _ _ _ _ Parent) as [Member|Other].
      - unfold enclosing in Member. apply orb_true_iff in Member as [Previous|Outside]; [exact (IH Previous)|].
        apply String.eqb_eq in Outside. subst owner.
        destruct (AguaLPendingTempListAfterHigh.reached input pins _ _ _ _ Parent)
          as [[Above _]|Good];[discriminate Above|exact Good].
      - cbn [locked] in Other. rewrite Pick in Other. discriminate. }
    destruct Prior as [_ [Direct High]].
    exact (conj Direct (conj (AguaLPendingTempListAfterTier.closed name fd Direct Lookup) High)).
Qed.
Theorem high k c s :
  At "aux_rule_fire" k c s -> AguaLPendingSlicePoolTier.tag s = W 1.
Proof. intro Path. exact (proj2 (proj2 (reached _ _ _ _ Path eq_refl))). Qed.
End Actual.
End AguaLPendingRuleStartTier.
