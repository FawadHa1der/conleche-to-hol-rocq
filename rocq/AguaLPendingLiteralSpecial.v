(** Local reasoning at the predecessor, ROM and power wrappers. The
    extracted successful prefixes include both room and cursor checks.
    All width-zero literal operands are harmless. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaPool AguaLArenaSlots AguaLArenaWriteRecord AguaLArenaMemory
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingHighRows
  AguaLPendingLiteralWrappers
  AguaCheckerSourceProgram AguaLPendingHighFrame AguaLPendingWorkerUnary
  AguaLPendingWorkerLimb AguaCheckerSourcePart034 AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaPool AguaLArenaSlots AguaLArenaWriteRecord AguaLArenaMemory
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingHighRows
  AguaLPendingLiteralWrappers.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralSpecial.
Local Notation P := AguaCheckerSourceProgram.

Module V := AguaLPendingWorkerUnary.
Module L := AguaLPendingWorkerLimb.
Module Fm := AguaLPendingHighFrame.

Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add set64 len64
  bound poolTier poolIndex.
Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setHeap setLocs setLoc Nat.eqb hd tl negb] in H;
  repeat rewrite plus in H;repeat rewrite shifted in H;repeat rewrite masked in H.

Lemma power_input k s :
  C.Hot (heap s) -> Scoped k (body AguaCheckerSourceFn1111) s.
Proof.
  intro Hot. split;[apply usual;reflexivity|]. intros x Test.
  reduce Test. destruct (U (W 1) <? U (locals s 3));reduce Test;[discriminate|].
  injection Test as Eq. subst x.
  split;[apply usual;reflexivity|]. intros y Read.
  assert (Same : heap y = heap s).
  { cbn [step] in Read. destruct (bind_ok Read) as [b [_ Tail]].
    destruct b.
    - destruct (bind_ok Tail) as [v [_ Result]]. injection Result as E. subst y. reflexivity.
    - injection Tail as E. subst y. reflexivity. }
  split;[apply usual;reflexivity|]. intros z Size. reduce Size.
  destruct (U (W 16777216) <? U (locals y 4));reduce Size;[discriminate|].
  injection Size as Eq. subst z. apply (powered k y). rewrite Same. exact Hot.
Qed.

Lemma predecessor k s : C.Hot (heap s) -> Scoped k (body AguaCheckerSourceFn1113) s.
Proof.
  intros [Small Hot]. split;[exact I|]. intros x H. reduce H.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read; reduce H;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At.
  change (poolTop (heap s) = ptr) in At. subst ptr.
  injection H as Eq. subst x.
  split;[exact I|]. intros y H2. reduce H2. injection H2 as E2. subst y.
  split;[exact I|]. intros z H3. reduce H3. injection H3 as E3. subst z.
  split;[apply usual;reflexivity|]. intros w H4. reduce H4.
  destruct (U (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s))))) <=?
    U (poolIndex (poolTop (heap s))));reduce H4;[discriminate|].
  injection H4 as E4. subst w.
  split;[exact I|]. intros p H5. reduce H5.
  destruct (bound (poolIndex (poolTop (heap s)))
    (words (heap s) (tierA 0 (poolTier (poolTop (heap s)))))) eqn:Room;
    reduce H5;[|discriminate]. injection H5 as E5. subst p.
  split;[exact I|]. intros q H6. reduce H6.
  match type of H6 with context [bound (W 0) ?xs] =>
    destruct (bound (W 0) xs) eqn:Slot end;
    reduce H6;[|discriminate]. injection H6 as E6. subst q.
  split;[apply usual;reflexivity|]. intros t Call. reduce Call.
  rewrite invoke_from_run in Call. reduce Call.
  lazymatch type of Call with
  | context[run ?prog ?fuel ?name ?args ?start] =>
    destruct (run prog fuel name args start) as [[vs out]|err] eqn:Sub;
      reduce Call;[|discriminate]
  end.
  injection Call as Done. subst t.
  change (run P k "nat_sub" [locals s 0;locals s 1;poolTop (heap s);W 1]
    (V.initial (heap s)) = Ok (vs,out)) in Sub.
  destruct (V.first _ Small Hot Room Slot) as [Cursor Plus].
  destruct (single (heap s) _ (W 1) Hot Room eq_refl Small Hot) as [Size [High1 _]].
  pose proof (proj2 (L.binary _ _ _ _ _ _ _ _ _ _ L.subtraction Sub Size High1)) as End.
  rewrite Cursor in End. split;[|intros;exact I]. apply literal.
  intros values Args. reduce Args. injection Args as Same. subst values.
  change (Inside out (add (poolTop (heap s)) (W 1)) (hd (W 0) vs)).
  intro Positive. rewrite End. apply Z.le_refl.
Qed.

Lemma rom k s : C.Hot (heap s) -> Scoped k (body AguaCheckerSourceFn1454) s.
Proof.
  intros [Small Hot]. split;[exact I|]. intros x H. reduce H.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read; reduce H;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At.
  change (poolTop (heap s) = ptr) in At. subst ptr.
  injection H as Eq. subst x.
  split;[exact I|]. intros y H2. reduce H2. injection H2 as E2. subst y.
  split;[exact I|]. intros z H3. reduce H3. injection H3 as E3. subst z.
  split;[apply usual;reflexivity|]. intros w H4. reduce H4.
  destruct (U (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s))))) <=?
    U (poolIndex (poolTop (heap s))));reduce H4;[discriminate|].
  injection H4 as E4. subst w.
  split.
  - split;[|exact I]. split;[|intros;exact I]. apply literal.
    intros values Args. reduce Args. injection Args as Same. subst values.
    intro Positive. change (0 < U (W 0)) in Positive. rewrite zero_unsigned in Positive. lia.
  - intros r Bypass. cbn [step] in Bypass.
    destruct (bind_ok Bypass) as [b [_ Tail]]. destruct b.
    + destruct (bind_ok Tail) as [[flag mid] [Inner Rest]].
      destruct (bind_ok Inner) as [vs [_ More]].
      destruct (bind_ok More) as [[rs next] [_ End]].
      injection End as Signal Done. subst flag. reduce Rest. discriminate.
    + injection Tail as Same. subst r.
      split;[exact I|]. intros p H5. reduce H5.
      destruct (bound (poolIndex (poolTop (heap s)))
        (words (heap s) (tierA 0 (poolTier (poolTop (heap s)))))) eqn:Room;
        reduce H5;[|discriminate]. injection H5 as E5. subst p.
      split;[exact I|]. intros q H6. reduce H6.
      match type of H6 with context [bound (W 0) ?xs] =>
        destruct (bound (W 0) xs) eqn:Slot end;
        reduce H6;[|discriminate]. injection H6 as E6. subst q.
      split;[|intros;exact I]. apply literal. intros values Args. reduce Args.
      injection Args as Pair. subst values.
      change (Inside (set64 (poolStore (heap s) (poolTop (heap s)) (locals s 0))
        (tier0 1) (W 0) (add (poolTop (heap s)) (W 1))) (poolTop (heap s)) (W 1)).
      intro Positive.
      assert (Plus : U (add (poolTop (heap s)) (W 1)) = U (poolTop (heap s)) + 1).
      { refine (proj2 (V.first _ Small Hot Room _)).
        change (bound (W 0) (words (poolStore (heap s) (poolTop (heap s)) (locals s 0)) (tier0 1)) = true) in Slot.
        unfold poolStore in Slot |- *.
        rewrite words_set64_other by discriminate.
        rewrite words_set64_other in Slot by discriminate.
        exact Slot. }
      change (bound (W 0) (words (poolStore (heap s) (poolTop (heap s)) (locals s 0)) (tier0 1)) = true) in Slot.
      rewrite (Fm.cursor _ _ Slot),Plus,one_unsigned. apply Z.le_refl.
Qed.
End AguaLPendingLiteralSpecial.
