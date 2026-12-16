(** Obtain the vector from the recursor's successful environment
    lookup and propagate exactly the fields passed by each call. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingPersistentCode AguaLPendingLqPath AguaLPendingPinReadLevel
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingParamVectors
  AguaLPendingParamSlpScope AguaCheckerSourcePart026 AguaCheckerSourcePart043
  AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingParamSlpScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamSlpSites.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingParamVectors.
Lemma major_code : lookup P "iota_rec_major" = Some AguaCheckerSourceFn0854.
Proof. reflexivity. Qed.
Lemma fire_code : lookup P "iota_rec_fire" = Some AguaCheckerSourceFn0851.
Proof. reflexivity. Qed.
Lemma fire2_code : lookup P "iota_rec_fire2" = Some AguaCheckerSourceFn0852.
Proof. reflexivity. Qed.
Lemma family_code : lookup P "iota_rec_fam" = Some AguaCheckerSourceFn0850.
Proof. reflexivity. Qed.
Lemma levels_code : lookup P "rec_fire_levels" = Some AguaCheckerSourceFn1397.
Proof. reflexivity. Qed.
Lemma slp_code : lookup P "slp_go" = Some AguaCheckerSourceFn1523.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub run exec invoke ld64 X64Words.eqb.
Local Ltac advance := let m0 := fresh "after" in let vs0 := fresh "replies" in
  apply skip_call;[reflexivity|intros m0 vs0].
Local Ltac bypass := apply guard;intro.
Local Ltac forward Fact :=
  split;[|intros;apply plain;reflexivity];intros args Eval _;
  cbn [evalArgs evalE bind] in Eval;injection Eval as Eq;subst args;
  split;[exact Fact|discriminate].

Lemma from_env m k s :
  Scope m "iota_rec_major" k (body AguaCheckerSourceFn0854) s.
Proof.
  cbn [body AguaCheckerSourceFn0854]. advance. advance. advance. advance. bypass.
  split;[apply plain;reflexivity|]. intros mid Keep Run.
  cbn [step evalArgs evalE bind] in Run. rewrite invoke_from_run in Run.
  match type of Run with
  | context [run ?p ?j ?f ?args ?w] =>
      destruct (run p j f args w) as [[vs t]|err] eqn:Find;[|discriminate Run]
  end.
  injection Run as Same. subst mid. apply guard. intro Valid.
  cbn [evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb] in Valid.
  injection Valid as Live. apply X64Words.eqb_false in Live.
  pose proof (row_transfer _ _ _ Keep (found _ _ _ _ _ _ Find Live)) as Pointer.
  bypass. advance. bypass. forward Pointer.
Qed.

Lemma first m k s : Row m (locals s 8) ->
  Scope m "iota_rec_fire" k (body AguaCheckerSourceFn0851) s.
Proof.
  intro Pointer. cbn [body AguaCheckerSourceFn0851].
  apply assign. intro. advance. forward Pointer.
Qed.
Lemma second m k s : Row m (locals s 8) ->
  Scope m "iota_rec_fire2" k (body AguaCheckerSourceFn0852) s.
Proof.
  intro Pointer. cbn [body AguaCheckerSourceFn0852].
  apply assign. intro. apply assign. intro. apply assign. intro.
  bypass. bypass. forward Pointer.
Qed.
Lemma family m k s : D.Table m -> Row m (locals s 7) ->
  Scope m "iota_rec_fam" k (body AguaCheckerSourceFn0850) s.
Proof.
  intros Table Pointer. cbn [body AguaCheckerSourceFn0850]. bypass.
  split;[|intros;apply plain;reflexivity]. intros vs Eval Keep.
  cbn [evalArgs evalE evalBin bind] in Eval.
  destruct (ld64 (heap s) (tier0 136) (add (locals s 8) (W 3))) as [a|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 8) (W 4))) as [b|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 8) (W 5))) as [c|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 4) (W 2))) as [d|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 4) (W 3))) as [e|err];[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 7) (W 2))) as [base|err] eqn:B;[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 7) (W 3))) as [count|err] eqn:C;[|discriminate].
  injection Eval as Eq. subst vs. split;[|discriminate].
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in B.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in C.
  exact (Table _ _ _ Pointer B C).
Qed.
Lemma levels m k s : D.Span m (locals s 6) (locals s 7) ->
  Scope m "rec_fire_levels" k (body AguaCheckerSourceFn1397) s.
Proof.
  intro Span. cbn [body AguaCheckerSourceFn1397]. advance. advance. apply assign. intro.
  split;[|intros;apply plain;reflexivity]. split;[apply plain;reflexivity|].
  apply stop. apply stop. forward Span.
Qed.

Lemma keep_inputs k test f g es fs s t :
  step P (exec P k) (Ite test (Call [9%nat] f es) (Call [9%nat] g fs)) s = Ok (Normal,t) ->
  locals t 0 = locals s 0 /\ locals t 1 = locals s 1.
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [[|] [_ Selected]];
    destruct (bind_ok Selected) as [vs [_ More]];
    destruct (bind_ok More) as [[replies mid] [Call Result]];
    injection Result as Eq;subst t;
    change (locals mid 0 = locals s 0 /\ locals mid 1 = locals s 1);
    rewrite (@invoke_locals _ _ _ _ _ _ _ Call);split;reflexivity.
Qed.

Lemma slp m k s : D.Span m (locals s 0) (locals s 1) ->
  Scope m "slp_go" k (body AguaCheckerSourceFn1523) s.
Proof.
  intro Span. cbn [body AguaCheckerSourceFn1523]. apply guard. intro Test.
  cbn [evalC evalCmp evalE bind] in Test. injection Test as Positive.
  apply X64Words.eqb_false in Positive.
  advance. split.
  - split;[apply plain;reflexivity|]. intros vs Eval Keep.
    cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb] in Eval.
    match type of Eval with
    | context [ld64 ?t ?a ?j] =>
        destruct (ld64 t a j) as [n|err] eqn:Read;[|discriminate]
    end.
    injection Eval as Eq. subst vs. split;[exact I|]. intros _.
    rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Read.
    exact (D.head _ _ _ _ Span Positive Read).
  - intros mid _ Run. destruct (keep_inputs _ _ _ _ _ _ _ _ Run) as [Base Count].
    apply stop. apply store. intro t. split;[|intros;exact I].
    intros args Eval _. cbn [evalArgs evalE evalBin bind] in Eval.
    injection Eval as Same. subst args. split;[|discriminate].
    change (D.Span m (add (locals mid 0) (W 1)) (sub (locals mid 1) (W 1))).
    rewrite Base,Count. exact (D.tail _ _ _ Span Positive).
Qed.
End AguaLPendingParamSlpSites.
Print Assumptions AguaLPendingParamSlpSites.slp.
