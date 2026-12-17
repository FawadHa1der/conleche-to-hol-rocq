(** Trace the actual selected rule from iota_rec_c through
    the constructor match to rec_fire_levels. The initial environment
    is used only for the selected rule's nonempty level vector.
    Adapted from AguaLPendingParamSlpSites. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingPinReadLevel AguaLPendingNameFrame AguaLPendingNameFields
  AguaLPendingTempRuleScope AguaLPendingTempRuleLookup AguaLPendingTempRuleRows
  AguaLPendingTempSubPath AguaCheckerSourcePart026 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingTempRuleScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRuleSites.
Local Notation P := AguaCheckerSourceProgram.
Lemma rec_code : lookup P "iota_rec_c" = Some AguaCheckerSourceFn0848.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub run exec invoke ld64 X64Words.eqb.
Local Ltac advance := let m0 := fresh "after" in let vs0 := fresh "replies" in
  apply skip_call;[reflexivity|intros m0 vs0].
Local Ltac bypass := apply guard;intros _ _.
Local Ltac forward Fact :=
  split;[|intros;apply plain;reflexivity];intros args Eval _;
  cbn [evalArgs evalE bind] in Eval;injection Eval as Eq;subst args;exact Fact.

Lemma recursor m k s : Scope m k (body AguaCheckerSourceFn0848) s.
Proof.
  cbn [body AguaCheckerSourceFn0848].
  split;[apply plain;reflexivity|]. intros mid Keep Run.
  cbn [step evalArgs evalE bind] in Run. rewrite invoke_from_run in Run.
  destruct (run P k "env_find" [locals s 3;locals s 1] (heap s)) as [[vs t]|err] eqn:Find;
    [|discriminate Run].
  injection Run as Same. subst mid. apply guard. intros _ Valid.
  change (Ok (X64Words.eqb (hd (W 0) vs) (W 0)) = Ok false) in Valid.
  injection Valid as Live. apply X64Words.eqb_false in Live.
  pose proof (row_transfer _ _ _ Keep (found _ _ _ _ _ _ Find Live)) as Pointer.
  apply guard. intros Stable Test.
  change (bind (ld64 t (tier0 136) (hd (W 0) (tl vs)))
    (fun v => Ok (negb (X64Words.eqb v (W 5)))) = Ok false) in Test.
  destruct (bind_ok Test) as [tag [Read Eq]]. injection Eq as Tagged.
  apply negb_false_iff in Tagged. apply X64Words.eqb_spec in Tagged. subst tag.
  change (Frame m t) in Stable.
  rewrite (load _ _ 136 _ Stable (or_introl eq_refl)) in Read.
  assert (Row0 : AguaLPendingTempRuleRows.Recursor m (hd (W 0) (tl vs))) by exact (conj Pointer Read).
  bypass. bypass. advance. advance. bypass. bypass. forward Row0.
Qed.

Lemma rule_call m k s y :
  AguaLPendingTempRuleRows.Recursor m (locals s 5) -> Frame m (heap s) ->
  step P (exec P k)
    (Call [16%nat;17%nat] "find_rule"
      [Ld64 136 (Binary BAdd (Var 5) (Const (W 7)));
       Ld64 136 (Binary BAdd (Var 5) (Const (W 8))); Var 12]) s = Ok (Normal,y) ->
  locals y 16 <> W 0 -> AguaLPendingTempRuleRows.Rule m (locals y 17).
Proof.
  intros Ptr Keep Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run) as (args & vs & t & Args & Find & Last).
  cbn [evalArgs evalE evalBin bind] in Args.
  destruct (ld64 (heap s) (tier0 136) (add (locals s 5) (W 7))) as [rules|err] eqn:Base;
    [|discriminate Args].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 5) (W 8))) as [count|err] eqn:Count;
    [|discriminate Args].
  injection Args as Eq. subst args.
  rewrite invoke_from_run in Find.
  destruct (run P k "find_rule" [rules;count;locals s 12] (heap s)) as [[reply after]|err] eqn:Scan;
    [|discriminate Find]. injection Find as Values Out. subst vs y.
  change (hd (W 0) reply <> W 0 -> AguaLPendingTempRuleRows.Rule m (hd (W 0) (tl reply))).
  intro Hit. destruct (AguaLPendingTempRuleLookup.selected _ _ _ _ _ _ _ Scan Hit) as (j & Bound & Position).
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Base.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Count.
  exists (locals s 5),rules,count,j.
  exact (conj Ptr (conj Base (conj Count (conj Bound Position)))).
Qed.

Lemma major m k s : AguaLPendingTempRuleRows.Recursor m (locals s 5) ->
  Scope m k (body AguaCheckerSourceFn0854) s.
Proof.
  intro Ptr. cbn [body AguaCheckerSourceFn0854].
  advance. advance. advance. advance. bypass. advance. bypass. bypass.
  split;[apply plain;reflexivity|]. intros mid Keep Run.
  apply guard. intros _ Test.
  change (Ok (X64Words.eqb (locals mid 16) (W 0)) = Ok false) in Test.
  injection Test as Live. apply X64Words.eqb_false in Live.
  assert (Hit : AguaLPendingTempRuleRows.Rule m (locals mid 17)).
  { eapply rule_call;[| |exact Run|exact Live];[exact Ptr|exact Keep]. }
  forward Hit.
Qed.

Lemma first m k s : AguaLPendingTempRuleRows.Rule m (locals s 9) ->
  Scope m k (body AguaCheckerSourceFn0851) s.
Proof.
  intro Rule. cbn [body AguaCheckerSourceFn0851].
  apply assign. intro. advance. forward Rule.
Qed.
Lemma second m k s : AguaLPendingTempRuleRows.Rule m (locals s 9) ->
  Scope m k (body AguaCheckerSourceFn0852) s.
Proof.
  intro Rule. cbn [body AguaCheckerSourceFn0852].
  apply assign. intro. apply assign. intro. apply assign. intro.
  bypass. bypass. forward Rule.
Qed.
Lemma family m k s : AguaLPendingTempRuleRows.Table m -> AguaLPendingTempRuleRows.Rule m (locals s 8) ->
  Scope m k (body AguaCheckerSourceFn0850) s.
Proof.
  intros Table Rule. cbn [body AguaCheckerSourceFn0850]. bypass.
  split;[|intros;apply plain;reflexivity]. intros vs Eval Keep.
  cbn [evalArgs evalE evalBin bind] in Eval.
  destruct (ld64 (heap s) (tier0 136) (add (locals s 8) (W 3))) as [mode|err] eqn:Mode;[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 8) (W 4))) as [base|err] eqn:Base;[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 8) (W 5))) as [count|err] eqn:Count;[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 4) (W 2))) as [d|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 4) (W 3))) as [e|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 7) (W 2))) as [a|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 7) (W 3))) as [b|err];[|discriminate].
  injection Eval as Eq. subst vs.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Mode.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Base.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Count.
  change (mode <> W 0 -> count <> W 0 -> AguaLPendingTempSubPath.Env m base count).
  intros Live Many. apply (Table (locals s 8) base count).
  exists mode. exact (conj Rule (conj Mode (conj Live (conj Base (conj Count Many))))).
Qed.
End AguaLPendingTempRuleSites.
Print Assumptions AguaLPendingTempRuleSites.major AguaLPendingTempRuleSites.family.
