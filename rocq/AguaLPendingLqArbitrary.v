(** Preservation through an arbitrary successful lvl_eq_c execution.
    A value of zero records a negative result. A raw reply of zero
    skips the memo write. A positive hit reuses the entry. Readability
    is required only for new positive answers against the distinguished
    zero key. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLEnvPromoteCv AguaLArenaPromotionList AguaLArenaNameLevelInvariant
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelGraph AguaLArenaMemoFindFunction AguaLPendingLevelMemo
  AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingGuardOrigin
  AguaLPendingLqSlots AguaLPendingLqInvoke AguaLPendingLqFrame AguaLPendingLqRange
  AguaCheckerSourceProgram AguaCheckerSourcePart031.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLEnvPromoteCv AguaLArenaPromotionList AguaLArenaNameLevelInvariant
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelGraph AguaLArenaMemoFindFunction AguaLPendingLevelMemo
  AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingGuardOrigin
  AguaLPendingLqSlots.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqArbitrary.

Definition Support m names levels z x y replies :=
  y = z -> head_word replies = W 2 ->
    NameLevelInvariant names levels m /\ physicalLevelView m z = Some NodeZero /\
    exists u, PhysicalLevel m x u.

Lemma negative : sub (W 1) (W 1) = W 0.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add mul sub ld64 invoke run
  X64Words.eqb physicalLevelView.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap negb] in H.

Lemma nonzero answers :
  AguaLPendingLqRange.Three (head_word answers) ->
  X64Words.eqb (head_word answers) (W 0) = false ->
  sub (head_word answers) (W 1) <> W 0 ->
  head_word answers = W 2.
Proof.
  intros [Zero|[One|Two]] Different Positive.
  - rewrite Zero,X64Words.eqb_refl in Different. discriminate.
  - rewrite One,negative in Positive. contradiction.
  - exact Two.
Qed.

Lemma record fuel m names levels z x y replies t :
  Valid m names levels z -> Support m names levels z x y replies ->
  run AguaCheckerSourceProgram fuel "lvl_eq_rec" [x;y] m = Ok (replies,t) ->
  Valid t names levels z.
Proof.
  intros Good Inputs Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rec_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn1001] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "lvl_eq" [x;y] m)
    as [[answers compared]|err] eqn:Eq; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingLqFrame.framed _ _ _ _ _
    (AguaLPendingLqFrame.comparison _ _ _ _ _ _ Eq) Good) as Before.
  destruct (X64Words.eqb (hd (W 0) answers) (W 0)) eqn:Test; reduce_body Body.
  - injection Body as Signal Last. subst sig last.
    change (State t (localsInit []) = State compared (localsInit [])) in Final.
    injection Final as Same. rewrite Same. exact Before.
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "lq_find" [x;y] compared)
      as [[slots found]|err] eqn:Find; reduce_body Body; [|discriminate].
    destruct (AguaLPendingLevelMemo.find _ _ _ _ _ _ Find) as (Same & Model & _).
    subst found. rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "lq_put"
      [x;y;sub (hd (W 0) answers) (W 1);hd (W 0) slots;hd (W 0) (tl slots)] compared)
      as [[writes after]|err] eqn:Put; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst sig last replies.
    change (State t (localsInit []) = State after (localsInit [])) in Final.
    injection Final as Same. subst t.
    refine (AguaLPendingLqInvoke.find_put k compared names levels z x y
      (sub (head_word answers) (W 1)) slots writes after Before _ Find Put).
    intros Key Positive.
    pose proof (nonzero answers (AguaLPendingLqRange.level _ _ _ _ _ _ Eq)
      Test Positive) as Answer.
    destruct (Inputs Key Answer) as (StateAt & Zero & u & Read). subst y.
    apply (AguaLPendingGuardOrigin.fresh names levels m x z u (Datatypes.S k) after
      StateAt Read Zero).
    change (hd (W 0) answers = W 2) in Answer. rewrite Answer in Put.
    exists k,answers,compared,slots,writes.
    exact (conj eq_refl (conj Eq (conj Answer (conj Find (conj Model Put))))).
Qed.

Theorem cached fuel m names levels z x y replies t :
  Valid m names levels z ->
  ((exists slot steps, memoFindModel schema m x y = [W 0;slot;steps]) ->
    Support m names levels z x y replies) ->
  run AguaCheckerSourceProgram fuel "lvl_eq_c" [x;y] m = Ok (replies,t) ->
  Valid t names levels z.
Proof.
  intros Good Inputs Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ memo_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0999] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "lq_find" [x;y] m)
    as [[slots found]|err] eqn:Find; reduce_body Body; [|discriminate].
  destruct (AguaLPendingLevelMemo.find _ _ _ _ _ _ Find)
    as (Same & Model & slot & steps & Cases). subst found.
  destruct (X64Words.eqb (hd (W 0) slots) (W 0)) eqn:Test; reduce_body Body.
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "lvl_eq_rec" [x;y] m)
      as [[answers after]|err] eqn:Rec; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst sig last replies.
    change (State t (localsInit []) = State after (localsInit [])) in Final.
    injection Final as Same. subst t.
    apply (record k m names levels z x y answers after Good); [|exact Rec].
    apply Inputs. exists slot,steps. rewrite <- Model.
    destruct Cases as [Miss|Hit]; [exact Miss|].
    apply X64Words.eqb_spec in Test. rewrite Hit in Test. cbn [hd] in Test.
    apply (f_equal U) in Test. rewrite !U_W in Test. discriminate.
  - assert (Hit : slots = [W 1;slot;steps]).
    { destruct Cases as [Miss|Hit]; [|exact Hit].
      rewrite Miss in Test. cbn [hd] in Test. rewrite X64Words.eqb_refl in Test. discriminate. }
    rewrite Hit in Body. reduce_body Body.
    destruct (ld64 m (tier0 105) (add (mul slot (W 4)) (W 3))) as [cell|err]
      eqn:Load; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst sig last.
    change (State t (localsInit []) = State m (localsInit [])) in Final.
    injection Final as Same. rewrite Same. exact Good.
Qed.
End AguaLPendingLqArbitrary.
Print Assumptions
  AguaLPendingLqArbitrary.nonzero
  AguaLPendingLqArbitrary.record
  AguaLPendingLqArbitrary.cached.
