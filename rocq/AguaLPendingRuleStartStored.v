(** At the first er_from_iw in tgt_stored_rules, registers 9 and 10
    contain the selected pair returned by aux_rule_fire. Use output
    slots 13 and 14 to distinguish this call from the expression copy. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingPinReadLevel AguaLPendingTempListScratchIwParam AguaLPendingTempListScratchIwCopy
  AguaLPendingRuleStartAux AguaLPendingRuleStartIw AguaLPendingRuleStartFill
  AguaCheckerSourcePart051.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleStartFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartStored.
Local Notation P := AguaCheckerSourceProgram.

Lemma code : lookup P "tgt_stored_rules" = Some AguaCheckerSourceFn1647.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke ld64 set64 bound.
Section Root.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call outputs _ _ => negb (Nat.eqb (hd 0%nat outputs) 13)
  | _ => true
  end.
Fixpoint Scope (k:nat) c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At "tgt_stored_rules" (Datatypes.S k) a s -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => quiet a = true
  | Call outputs _ es => outputs = [13%nat;14%nat] -> forall src n,
      evalArgs es s = Ok [src;n] -> AguaLPendingTempListScratchIwCopy.Span (heap s) src n
  | _ => True
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - intro Eq. subst xs. discriminate Safe.
Qed.
Lemma ready k s : Scope k (body AguaCheckerSourceFn1647) s.
Proof.
  cbn [body AguaCheckerSourceFn1647].
  split;[apply plain;reflexivity|]. intros mid _ _.
  split;[apply plain;reflexivity|]. intros before _ _.
  split;[apply plain;reflexivity|]. intros last Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & vs & after & Args & Call & End).
  change (Ok [locals before 3;locals before 2] = Ok args) in Args.
  injection Args as Eq. subst args last.
  pose proof (AguaLPendingRuleStartAux.vector input pins k
    (locals before 3) (locals before 2) (heap before) vs (heap after)
    (@Descend _ _ _ _ _ _ _ _ _ _ [locals before 3;locals before 2] _ Path eq_refl AguaLPendingRuleStartAux.code)
    (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ Call)) as Span.
  split;[|intros;apply plain;reflexivity].
  intros _ src n Read.
  change (Ok [hd (W 0) (tl vs);hd (W 0) (tl (tl vs))] = Ok [src;n]) in Read.
  injection Read as Off Len. subst src n. exact Span.
Qed.
Lemma reached owner n c s : At owner n c s ->
  owner = "tgt_stored_rules" -> match n with O => True | Datatypes.S k => Scope k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - exact (proj1 (IH Which)).
  - subst owner. exact (proj2 (IH eq_refl) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (plain _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - subst f. rewrite code in Lookup.
    injection Lookup as Eq. subst fd. destruct k;[exact I|exact (ready _ _)].
Qed.

Theorem first k es s src n vs t :
  At "tgt_stored_rules" (Datatypes.S k) (Call [13%nat;14%nat] "er_from_iw" es) s ->
  evalArgs es s = Ok [src;n] ->
  invoke P (exec P k) "er_from_iw" [src;n] s = Ok (vs,t) ->
  vs = [hd (W 0) vs;n] /\ Preserve (heap s) (heap t) /\ Filled (heap t) (hd (W 0) vs) n.
Proof.
  intros Path Args Run.
  exact (AguaLPendingRuleStartIw.allocated _ _ _ _ _ _
    (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ Run)
    (reached _ _ _ _ Path eq_refl eq_refl src n Args)).
Qed.
End Root.
End AguaLPendingRuleStartStored.
