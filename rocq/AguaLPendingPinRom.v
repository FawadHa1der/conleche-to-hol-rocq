(** Only an rci_ci invocation on the recursive slot-30 ROM walk can
    lose an already decoded group in and_pin_ok. Retain the exact
    arguments, prior walk steps and EREC prefix at the entry. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvRec AguaLErecCiWrites
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLPendingDecode
  AguaLPendingLoss AguaLPendingPinGuard AguaLPendingIndBlock
  AguaCheckerSourceProgram AguaCheckerSourcePart042 AguaCheckerSourcePart043
  AguaCheckerSourcePart044.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLEnvRec AguaLErecCiWrites AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLPendingDecode AguaLPendingLoss AguaLPendingPinGuard.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPinRom.

Lemma rom_code : lookup AguaCheckerSourceProgram "rom_and_pin" = Some AguaCheckerSourceFn1438.
Proof. reflexivity. Qed.
Lemma block_code : lookup AguaCheckerSourceProgram "rci_block" = Some AguaCheckerSourceFn1375.
Proof. reflexivity. Qed.
Lemma walk_code : lookup AguaCheckerSourceProgram "rci_block_to" = Some AguaCheckerSourceFn1376.
Proof. reflexivity. Qed.

Definition boot m := State m (localsInit []).
Definition iw m d answers := set64 m (tier0 200) d (hd (W 0) answers).
Definition following answers := hd (W 0) (tl answers).

(** This prefix stops just before the first missing group. In particular,
    the recursive loss witness cannot be an arbitrary call to rci_ci. *)
Inductive Reaches g group :
    nat -> word -> word -> word -> mem -> nat -> word -> mem -> Prop :=
| here k src d n m :
    X64Words.eqb n (W 0) = false ->
    Reaches g group (Datatypes.S k) src d n m k src m
| later k src d n m answers after budget target site :
    X64Words.eqb n (W 0) = false ->
    run AguaCheckerSourceProgram k "rci_ci" [src] m = Ok (answers,after) ->
    Reads after g group ->
    bound d (words after (tier0 200)) = true ->
    Reaches g group k (following answers) (add d (W 1)) (sub n (W 1)) (iw after d answers)
      budget target site ->
    Reaches g group (Datatypes.S k) src d n m budget target site.

Definition LossOnWalk fuel src d n m g group :=
  exists budget target site answers after,
    Reaches g group fuel src d n m budget target site /\
    budget < fuel /\ PoolSmall site /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram budget)
      "rci_ci" [target] (boot site) = Ok (answers,boot after) /\
    Reads site g group /\ ~ Reads after g group.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb bound invoke run decVG.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma walk_loss fuel src d n m values t g group :
  PoolSmall m ->
  run AguaCheckerSourceProgram fuel "rci_block_to" [src;d;n] m = Ok (values,t) ->
  Reads m g group -> ~ Reads t g group ->
  LossOnWalk fuel src d n m g group.
Proof.
  revert src d n m values t.
  induction fuel as [|k IH]; intros src d n m values t Size Run Entry Missing;
    destruct (@invoke_body _ _ _ _ _ _ _ _ walk_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1376 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - injection Body as Signal StateEq. subst last. assert (EndHeap : t = m) by exact (f_equal heap Final).
    exfalso. apply Missing. rewrite EndHeap. exact Entry.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "rci_ci" [src] m)
      as [[answers after]|err] eqn:Call; reduce_body Body; [|discriminate].
    destruct (bound d (words after (tier0 200))) eqn:Valid; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rci_block_to"
      [hd (W 0) (tl answers);add d (W 1);sub n (W 1)]
      (set64 after (tier0 200) d (hd (W 0) answers)))
      as [[out next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst last.
    assert (EndHeap : t = next) by (exact (f_equal heap Final)). subst t.
    destruct (reads_dec after g group) as [Kept|Lost].
    + pose proof (call_pool _ _ _ _ _ _ _ (from_run _ _ _ _ _ _ Call) Size) as Small.
      destruct (IH _ _ _ (iw after d answers) _ _ Small Tail Kept Missing) as
        (budget & target & site & replies & done & Path & Less & Room & Hit & Read & Loss).
      exists budget,target,site,replies,done. split.
      * exact (later g group k src d n m answers after budget target site Zero Call Kept Valid Path).
      * split; [lia|]. exact (conj Room (conj Hit (conj Read Loss))).
    + exists k,src,m,answers,after.
      split; [exact (here g group k src d n m Zero)|]. split; [lia|].
      split; [exact Size|]. split; [exact (from_run _ _ _ _ _ _ Call)|].
      exact (conj Entry Lost).
Qed.

Definition SlotTrace k m final g group :=
  exists slot m1 counts m2 reset m3 bases m4 values,
    run AguaCheckerSourceProgram k "rci_slot" [W 30] m = Ok (slot,m1) /\
    run AguaCheckerSourceProgram k "rom_u64" [hd (W 0) slot] m1 = Ok (counts,m2) /\
    run AguaCheckerSourceProgram k "rci_fresh" [] m2 = Ok (reset,m3) /\
    run AguaCheckerSourceProgram k "iw_alloc" [hd (W 0) counts] m3 = Ok (bases,m4) /\
    run AguaCheckerSourceProgram k "rci_block_to"
      [add (hd (W 0) slot) (W 8);hd (W 0) bases;hd (W 0) counts] m4 = Ok (values,final) /\
    erecP m4 = erecP m /\
    LossOnWalk k (add (hd (W 0) slot) (W 8)) (hd (W 0) bases) (hd (W 0) counts) m4 g group.

Lemma stable_run name k args m values t :
  stable name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (values,t) ->
  PoolSmall m -> PoolSmall t /\ erecP t = erecP m.
Proof.
  intros Safe Call Size. pose proof (from_run _ _ _ _ _ _ Call) as Run.
  exact (conj (call_pool _ _ _ _ _ _ _ Run Size) (preserved _ _ _ _ _ _ Safe Run)).
Qed.

Lemma block_loss fuel m values t g group :
  PoolSmall m ->
  run AguaCheckerSourceProgram fuel "rci_block" [W 30] m = Ok (values,t) ->
  Reads m g group -> ~ Reads t g group ->
  exists k, fuel = Datatypes.S k /\ SlotTrace k m t g group.
Proof.
  intros Size Run Entry Missing.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1375 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_slot" [W 30] m)
    as [[slot m1]|err] eqn:Slot; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [hd (W 0) slot] m1)
    as [[counts m2]|err] eqn:Len; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_fresh" [] m2)
    as [[reset m3]|err] eqn:Fresh; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [hd (W 0) counts] m3)
    as [[bases m4]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_block_to"
    [add (hd (W 0) slot) (W 8);hd (W 0) bases;hd (W 0) counts] m4)
    as [[vs done]|err] eqn:Walk; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst last.
  assert (EndHeap : t = done) by exact (f_equal heap Final). subst t.
  destruct (stable_run "rci_slot" _ _ _ _ _ eq_refl Slot Size) as [A F1].
  destruct (stable_run "rom_u64" _ _ _ _ _ eq_refl Len A) as [B F2].
  destruct (stable_run "rci_fresh" _ _ _ _ _ eq_refl Fresh B) as [C F3].
  destruct (stable_run "iw_alloc" _ _ _ _ _ eq_refl Alloc C) as [D F4].
  assert (Frame : erecP m4 = erecP m) by (rewrite F4,F3,F2,F1; reflexivity).
  exists k. split; [reflexivity|]. exists slot,m1,counts,m2,reset,m3,bases,m4,vs.
  split; [exact Slot|]. split; [exact Len|]. split; [exact Fresh|]. split; [exact Alloc|].
  split; [exact Walk|]. split; [exact Frame|].
  apply (walk_loss k _ _ _ m4 vs done g group D Walk); [|exact Missing].
  unfold Reads. rewrite Frame. exact Entry.
Qed.

Lemma rom_loss fuel s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rom_and_pin" [] s = Ok (values,t) ->
  Reads (heap s) g group -> ~ Reads (heap t) g group ->
  exists k, fuel = Datatypes.S (Datatypes.S k) /\ SlotTrace k (heap s) (heap t) g group.
Proof.
  intros Size Run Entry Missing.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rom_code Run)
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1438 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_block" [W 30] (heap s))
    as [[vs after]|err] eqn:Block; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst last t.
  destruct (block_loss k (heap s) vs after g group Size Block Entry Missing) as (j & -> & Witness).
  exists j. exact (conj eq_refl Witness).
Qed.

Definition PinLoss fuel i m final g group :=
  declWord m i 1 = W 6 /\ declWord m i 5 = W 2 /\
  exists k start blocks packed table ready rom pinned,
    fuel = Datatypes.S (Datatypes.S (Datatypes.S k)) /\
    Named (Datatypes.S (Datatypes.S k)) i m final /\
    heap start = m /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)))
      "ind_block_to_erec" [i] start = Ok (blocks,packed) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)))
      "er_to_iw" [hd (W 0) blocks;hd (W 0) (tl blocks)]
      (setLocs packed [7%nat;8%nat] blocks) = Ok (table,ready) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)))
      "rom_and_pin" [] (setLocs ready [9%nat;10%nat] table) = Ok (rom,pinned) /\
    ArrExt (erecP m) (erecP (heap ready)) /\ erecP final = erecP (heap pinned) /\
    SlotTrace k (heap ready) (heap pinned) g group.

Theorem pin_loss fuel i s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "and_pin_ok" [i] s = Ok (values,t) ->
  Reads (heap s) g group -> ~ Reads (heap t) g group ->
  PinLoss fuel i (heap s) (heap t) g group.
Proof.
  intros Size Guard Entry Missing.
  destruct (AguaLPendingPinGuard.guard _ _ _ _ _ Guard) as
    [Same|(depth & Fuel & Tag & Kind & Case)].
  - exfalso. apply Missing. unfold Reads. rewrite Same. exact Entry.
  - pose proof Case as Trace.
    destruct Case as (off & len & named & results & start & _ & _ & _ & _ & _ & _ & Begin &
      blocks & packed & table & ready & rom & pinned & args & answers & last &
      Ind & Copy & Rom & _ & _ & Mid & EndHeap).
    rewrite <- Begin in Size.
    pose proof (AguaLPendingIndBlock.extension depth i start blocks packed Size Ind) as Grow.
    rewrite Begin, <- Mid in Grow.
    pose proof (call_pool _ _ _ _ _ _ _ Ind Size) as A.
    pose proof (call_pool _ _ _ _ _ _ _ Copy A) as B.
    assert (Before : Reads (heap ready) g group) by (exact (decVG_ext _ _ _ _ Grow Entry)).
    assert (After : ~ Reads (heap pinned) g group).
    { intro Read. apply Missing. unfold Reads. rewrite EndHeap. exact Read. }
    destruct (rom_loss _ (setLocs ready [9%nat;10%nat] table) _ _ _ _ B Rom Before After)
      as (k & Depth & Walk).
    subst depth. split; [exact Tag|]. split; [exact Kind|].
    exists k,start,blocks,packed,table,ready,rom,pinned.
    split; [exact Fuel|]. split; [exact Trace|]. split; [exact Begin|].
    split; [exact Ind|]. split; [exact Copy|]. split; [exact Rom|].
    exact (conj Grow (conj EndHeap Walk)).
Qed.
End AguaLPendingPinRom.
Print Assumptions AguaLPendingPinRom.walk_loss.
Print Assumptions AguaLPendingPinRom.pin_loss.
