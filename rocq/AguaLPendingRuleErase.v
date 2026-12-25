(** Clearing the stamp invalidates its whole pair. The pointer written
    beside it is immaterial even when another key has the same index.
    Follow both the single erasure and the recursive installation rollback. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLEnvPromoteCv
  AguaLProtectedArray AguaLPendingNameFrame AguaLPendingNameFields
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingRuleBanks
  AguaLPendingTempListScratchIwParam AguaLAbiLayout AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaCheckerSourcePart014 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLErecAllocMeaning AguaLEnvPromoteCv AguaLProtectedArray AguaLAbiLayout
  AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleErase.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation ix := AguaLPendingNameFields.offset.
Local Notation Banks := AguaLPendingNameFrame.banks.

Lemma erase_code : lookup P "env_erase" = Some AguaCheckerSourceFn0451.
Proof. reflexivity. Qed.
Lemma installed_code : lookup P "erase_installed" = Some AguaCheckerSourceFn0470.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

(** No bound on the pointer slot is needed for this backward implication. *)
Lemma cleared m a h p :
  bound (ix h) (words m (tier0 a)) = true ->
  forall q, Row (set64 (set64 m (tier0 a) (ix h) (W 0))
    (tier0 a) (add (ix h) (W 1)) p) q -> Row m q.
Proof.
  intros Inside q (b & j & stamp & B & Live & Nonzero & Ptr).
  destruct (Nat.eq_dec b a) as [Same|Other].
  - subst b.
    pose proof (AguaLPendingRuleBanks.earlier _ _ _ p _ _
      (AguaLPendingRuleBanks.apart h j) Live) as First.
    assert (Distinct : ix h <> ix j).
    { intro Equal. rewrite <- Equal in First.
      rewrite (AguaLPendingRuleBanks.at_write m (tier0 a) (ix h) (W 0) Inside) in First.
      injection First as Zero. exact (Nonzero (eq_sym Zero)). }
    exists a,j,stamp. split;[exact B|]. split.
    + exact (AguaLPendingRuleBanks.earlier _ _ _ (W 0) _ _ Distinct First).
    + split;[exact Nonzero|]. apply (AguaLPendingRuleBanks.earlier _ _ (ix h) (W 0)).
      * intro Equal. exact (AguaLPendingRuleBanks.apart j h (eq_sym Equal)).
      * exact (AguaLPendingRuleBanks.earlier _ _ _ p _ _
          (AguaLPendingRuleBanks.pairs h j Distinct) Ptr).
  - rewrite !AguaLPendingRuleBanks.separate in Live by exact Other.
    rewrite !AguaLPendingRuleBanks.separate in Ptr by exact Other.
    exists b,j,stamp. exact (conj B (conj Live (conj Nonzero Ptr))).
Qed.

Theorem clear fuel h p m vs t :
  run P fuel "env_row_set" [h;W 0;p] m = Ok (vs,t) ->
  forall q, Row t q -> Row m q.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleBanks.set_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0458 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "env_ix" [h] m) as [[values mid]|err] eqn:Index;
    reduce_body Body;[|discriminate].
  intros q Here. apply (AguaLPendingNameFields.row_transfer m mid q
    (AguaLPendingNameFrame.call k "env_ix" [h] m values mid eq_refl Index)).
  rewrite (AguaLPendingNameFields.ix _ _ _ _ _ Index) in Body.
  repeat match type of Body with
  | context [if X64Words.eqb ?x ?y then _ else _] =>
      destruct (X64Words.eqb x y);reduce_body Body
  end;try discriminate Body.
  all: repeat match type of Body with
  | context [if bound ?i ?xs then _ else _] =>
      let Slot := fresh "Slot" in
      destruct (bound i xs) eqn:Slot;reduce_body Body;[|discriminate Body]
  end.
  all: injection Body as Signal Done;subst last;
    pose proof (f_equal heap Final) as End;cbn [heap setHeap] in End;rewrite End in Here;
    refine (cleared mid _ h p _ q Here);assumption.
Qed.

Local Ltac reduce_body_args H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit Nat.eqb hd tl heap] in H.

Theorem erase fuel args m vs t :
  run P fuel "env_erase" args m = Ok (vs,t) ->
  forall q, Row t q -> Row m q.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ erase_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0451 body] in Body.
  reduce_body_args Body. unfold localsInit in Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "env_row_set" [nth 0 args (W 0);W 0;W 0] m)
    as [[values after]|err] eqn:Write;reduce_body_args Body;[|discriminate].
  injection Body as Signal Done. subst last.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  exact (clear k _ _ _ _ _ Write).
Qed.

Lemma read fuel a m vs t : run P fuel "erec_rd1" [a] m = Ok (vs,t) -> t = m.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleRecursor.read_tag_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0476 body] in Body. reduce_body Body.
  destruct (ld64 m (tier0 136) a);reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst last. exact (f_equal heap Final).
Qed.

Theorem walk fuel args m vs t :
  run P fuel "erase_installed" args m = Ok (vs,t) ->
  forall q, Row t q -> Row m q.
Proof.
  revert args m vs t. induction fuel as [|k IH];intros args m vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ installed_code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
    [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0470 body] in Body.
  reduce_body_args Body. unfold localsInit in Body.
  destruct (X64Words.eqb (nth 1 args (W 0)) (W 0));reduce_body_args Body.
  - injection Body as Signal Done. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t. intros q Here. exact Here.
  - destruct (ld64 m (tier0 135) (nth 0 args (W 0))) as [ptr|err];
      reduce_body_args Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "erec_rd1" [add ptr (W 1)] m)
      as [[key m1]|err] eqn:Read;reduce_body_args Body;[|discriminate].
    pose proof (read _ _ _ _ _ Read) as Same. subst m1.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "env_erase" [hd (W 0) key] m)
      as [[out m2]|err] eqn:One;reduce_body_args Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "erase_installed"
      [sub (nth 0 args (W 0)) (W 1);sub (nth 1 args (W 0)) (W 1)] m2)
      as [[reply final]|err] eqn:More;reduce_body_args Body;[|discriminate].
    injection Body as Signal Done. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    intros q Here. exact (erase _ _ _ _ _ One q (IH _ _ _ _ More q Here)).
Qed.

(** These two loops update a different array family. Check the complete
    transitive footprint, including tiered stores through tbl_row_set. *)
Definition table_name name := existsb (String.eqb name)
  ["erase_installed_tables";"index_promoted_tables";"tbl_at";"erec_rd1";"tbl_row_set";"tbl_ix"].
Lemma table_check :
  forallb (fun a => arrayProgramSafeb a table_name P) Banks = true.
Proof. vm_compute. reflexivity. Qed.

Local Transparent ld64.
Theorem table_rows fuel name args m vs t :
  table_name name = true ->
  run P fuel name args m = Ok (vs,t) -> forall q, Row t q -> Row m q.
Proof.
  intros Member Run q (b & j & stamp & B & Live & Nonzero & Ptr).
  pose proof table_check as Check. rewrite forallb_forall in Check.
  assert (Words : words t (tier0 b) = words m (tier0 b)).
  { exact (call_array_preserved b table_name P fuel name args
      (State m (localsInit [])) vs (State t (localsInit []))
      (array_program_closed b table_name P (Check b B)) Member
      (from_run _ _ _ _ _ _ Run) (tier0 b) eq_refl). }
  unfold ld64 in Live,Ptr. rewrite Words in Live,Ptr.
  exists b,j,stamp. exact (conj B (conj Live (conj Nonzero Ptr))).
Qed.


Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.

Theorem single fuel args m vs t :
  PoolSmall m -> run P fuel "env_erase" args m = Ok (vs,t) ->
  Live m -> Published m -> Live t /\ Published t.
Proof.
  intros Small Run. exact (AguaLPendingRuleBanks.transport input pins m t
    (AguaLPendingRuleBanks.block fuel "env_erase" args m vs t eq_refl Small Run)
    (erase fuel args m vs t Run)).
Qed.

Theorem installed fuel args m vs t :
  PoolSmall m -> run P fuel "erase_installed" args m = Ok (vs,t) ->
  Live m -> Published m -> Live t /\ Published t.
Proof.
  intros Small Run. exact (AguaLPendingRuleBanks.transport input pins m t
    (AguaLPendingRuleBanks.block fuel "erase_installed" args m vs t eq_refl Small Run)
    (walk fuel args m vs t Run)).
Qed.

Theorem tables fuel name args m vs t :
  (name = "erase_installed_tables" \/ name = "index_promoted_tables") ->
  PoolSmall m -> run P fuel name args m = Ok (vs,t) ->
  Live m -> Published m -> Live t /\ Published t.
Proof.
  intros Which Small Run. destruct Which as [-> | ->].
  - exact (AguaLPendingRuleBanks.transport input pins m t
      (AguaLPendingRuleBanks.block fuel "erase_installed_tables" args m vs t eq_refl Small Run)
      (table_rows fuel "erase_installed_tables" args m vs t eq_refl Run)).
  - exact (AguaLPendingRuleBanks.transport input pins m t
      (AguaLPendingRuleBanks.block fuel "index_promoted_tables" args m vs t eq_refl Small Run)
      (table_rows fuel "index_promoted_tables" args m vs t eq_refl Run)).
Qed.

(** The size fact is automatic at an actual loaded call site. The
    invocation lemmas above allow arbitrary argument lists, including
    the default words supplied by localsInit. *)
Definition supported name := existsb (String.eqb name)
  ["env_erase";"erase_installed";"erase_installed_tables";"index_promoted_tables"].

Theorem preserve owner k outputs name es s args vs t :
  supported name = true ->
  At owner (Datatypes.S k) (Call outputs name es) s ->
  invoke P (exec P k) name args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Names Site Call.
  pose proof (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site) as Small.
  pose proof (as_run k name args s vs t Call) as Run.
  unfold supported in Names. apply existsb_exists in Names as (f & Found & Same).
  apply String.eqb_eq in Same. subst name.
  destruct Found as [<- | [<- | [<- | [<- | []]]]].
  - exact (single _ _ _ _ _ Small Run).
  - exact (installed _ _ _ _ _ Small Run).
  - exact (tables k "erase_installed_tables" args _ _ _ (or_introl eq_refl) Small Run).
  - exact (tables k "index_promoted_tables" args _ _ _ (or_intror eq_refl) Small Run).
Qed.
End Loaded.
End AguaLPendingRuleErase.

Print Assumptions ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.erase_code
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.installed_code
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.cleared
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.clear
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.erase
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.read
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.walk
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.table_check
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.table_rows
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.single
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.installed
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.tables
  ConLeche.AguaLPendingRuleErase.AguaLPendingRuleErase.preserve.
