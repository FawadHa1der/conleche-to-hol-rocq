(** A successful rci_rule initializes the descriptor it was given.
    At the nested branch its level vector follows the descriptor
    reservation. The expression vector and final expression write may
    touch the descriptor's last words but leave those levels intact. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartFill AguaLPendingRuleHistories AguaLPendingRuleRecursor
  AguaLPendingRuleCopies AguaLPendingRuleBanks AguaLPendingBasisWidth
  AguaLPendingBlockRecord AguaLPendingRuleSum AguaLPendingRuleStored
  AguaLPendingRuleHeaders AguaLPendingRulePublish
  AguaLPendingPinReadLevel AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleNested AguaLPendingRuleBasisRom
  AguaLPendingDeclSafe AguaLPendingRomCi AguaLPendingRomCv AguaLPendingRomCaps
  AguaLPendingRomRule AguaLPendingRomVector AguaLPendingRuleRoom
  AguaCheckerSourcePart043 AguaLPendingRuleRomSpan AguaLPendingRuleRomCi
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLBcePostContract AguaLBcePost.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRomRow.
Local Notation P := AguaCheckerSourceProgram.

Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.
Local Notation reached := AguaLPendingRuleHistoryAllocation.reached.
Local Opaque AguaCheckerSourceProgram W U add sub mul abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Local Notation single := AguaLPendingRuleHistoryWriters.one.
Local Notation below := AguaLPendingRuleRomSpan.below.
Local Notation bigger := AguaLPendingRuleRomSpan.bigger.

Definition touch m q j value := set64 m (tier0 136) (add q (W j)) value.
Definition pair m q j d n := touch (touch m q j d) q (j+1) n.
Definition Write m q j d :=
  bound (add q (W j)) (words m (tier0 136)) = true /\
  bound (add q (W (j+1))) (words (touch m q j d) (tier0 136)) = true.

Lemma pair_frame m q j d n :
  0 <= j -> U q + j + 2 <= span m ->
  Frame m (pair m q j d n) (U q + j) (U q + j + 2).
Proof.
  intros Nonneg Upper. pose proof (limit m).
  refine (join m (touch m q j d) (pair m q j d n) _ _ _ _);cbv beta delta [pair touch].
  - apply single. rewrite AguaLPendingBlockRecord.offset by lia. lia.
  - apply single. rewrite AguaLPendingBlockRecord.offset by lia. lia.
Qed.
Lemma pair_read m q j d n :
  0 <= j -> U q + j + 2 <= span m -> Write m q j d ->
  cell (pair m q j d n) q j = d /\ cell (pair m q j d n) q (j+1) = n.
Proof.
  intros Nonneg Upper [Base Count]. pose proof (limit m).
  unfold pair,touch,cell. split.
  - rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.separate;lia).
    now apply read_word_here.
  - now apply read_word_here.
Qed.
Lemma reading k f args m vs t l r :
  AguaLPendingDeclSafe.stable f = true -> PoolSmall m ->
  run P k f args m = Ok (vs,t) -> Frame m t l r.
Proof.
  intros Safe Small Run. exact (kept _ _ _ _
    (AguaLPendingRomCv.stable_run _ _ _ _ _ _ _ Safe (initial m Small) Run)).
Qed.
Lemma piece k loop src m q j n bases a vs t :
  0 <= j -> U q + j + 2 <= span m -> PoolSmall m ->
  run P k "erec_alloc" [n] m = Ok (bases,a) ->
  let d := hd (W 0) bases in
  Write a q j d ->
  (loop = "rci_lvls_to" \/ loop = "rom_exprs_to") ->
  run P k loop [src;d;n] (pair a q j d n) = Ok (vs,t) ->
  Frame m t (U q + j) (U q + j + 2) /\
  cell t q j = d /\ cell t q (j+1) = n /\
  span m <= U d /\ U d + U n <= span t.
Proof.
  cbv zeta. intros Nonneg Upper Small Alloc Filled Kind Run.
  set (d := hd (W 0) bases) in *.
  destruct (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small Alloc)
    as [Low Top]. fold d in Low,Top.
  pose proof (U_range d). pose proof (U_range n). pose proof (U_range q). pose proof (limit a).
  pose proof (proj1 (AguaLEnvPromoteKeep.alloc (pool m) k n (State m (localsInit [])) _ _
    (initial _ Small) (from_run _ _ _ _ _ _ Alloc))) as Kept.
  set (w := pair a q j d n) in *.
  assert (Size : PoolSmall w).
  { unfold w,pair,touch,PoolSmall. rewrite !size_set64. exact (proj1 Kept). }
  assert (High : span w = U d + U n).
  { unfold w,pair,touch. rewrite !AguaLPendingRuleNested.unchanged. exact Top. }
  assert (Cut : 0 <= U d <= span w) by lia.
  assert (Space : Room (below w (U d)) d (U n)).
  { unfold Room. rewrite AguaLPendingRuleRomSpan.cut_length by exact Cut. lia. }
  assert (Preserve : Keep (below w (U d)) t /\ span w <= span t).
  { pose proof (AguaLPendingRuleRomSpan.start w (U d) Size) as Start.
    destruct Kind as [-> | ->];split.
    - exact (AguaLPendingRomVector.levels _ _ _ _ _ _ _ _ Start Space Run).
    - exact (proj2 (bigger k "rci_lvls_to" [src;d;n] w vs t eq_refl Size Run)).
    - exact (AguaLPendingRomVector.expressions _ _ _ _ _ _ _ _ Start Space Run).
    - exact (proj2 (bigger k "rom_exprs_to" [src;d;n] w vs t eq_refl Size Run)). }
  destruct Preserve as [Old Growth].
  pose proof (proj2 (AguaLPendingRuleRomSpan.cells w (U d) t Cut Old)) as Cells.
  pose proof (pair_frame a q j d n Nonneg ltac:(lia)) as Writes.
  pose proof (join m a w _ _ (kept m a _ _ Kept) Writes) as Earlier.
  destruct (pair_read a q j d n Nonneg ltac:(lia) Filled) as [Base Count].
  assert (Read : forall i, 0 <= i <= j+1 -> cell t q i = cell w q i).
  { intros i Offset. unfold cell. apply Cells. rewrite AguaLPendingBlockRecord.offset by lia. lia. }
  split.
  - split;[lia|]. intros x Inside Outside.
    rewrite (Cells x ltac:(lia)). exact (proj2 Earlier _ Inside Outside).
  - rewrite (Read j ltac:(lia)),(Read (j+1) ltac:(lia)).
    refine (conj Base (conj Count (conj Low _))). rewrite <- High. exact Growth.
Qed.

(** Consume only leading primitive statements. The test on stores
    demands that they target the row addressed by local 1, which
    the prefix itself must not overwrite. *)
Definition location e :=
  match e with
  | Var x => Nat.eqb x 1
  | Binary BAdd (Var x) (Const y) => Nat.eqb x 1 && (U y <? 11)
  | _ => false
  end.
Definition plain c :=
  AguaLPendingRuleRoom.unchanged c &&
  match c with
  | Assign _ _ => true
  | Call _ f _ => AguaLPendingDeclSafe.stable f
  | St64 a i _ => Nat.eqb a 136 && location i
  | _ => false
  end.
Fixpoint skip_first count c :=
  match count,c with
  | O,_ => Some c
  | Datatypes.S n,Seq a b => if plain a then skip_first n b else None
  | _,_ => None
  end.

Lemma inside e s i : location e = true -> evalE e s = Ok i ->
  U (locals s 1) + 11 < wordModulus -> U (locals s 1) <= U i < U (locals s 1) + 11.
Proof.
  destruct e as [constant|x|op l r|a j|a j|a|a|c l r|data j|g|
    a tier j|a tier|source j|a tier j|a tier j high];
    cbn [location];try discriminate.
  - intros X Read Bound. apply Nat.eqb_eq in X. subst x.
    cbn [evalE] in Read. injection Read as Eq. subst i. lia.
  - destruct op;try discriminate. destruct l;try discriminate. destruct r;try discriminate.
    intros Safe Read Bound. apply andb_true_iff in Safe as [X Len].
    apply Nat.eqb_eq in X. apply Z.ltb_lt in Len. subst.
    cbn [evalE evalBin bind] in Read.
    match type of Read with
    | Ok (add _ ?w) = _ => pose proof (U_range w)
    end.
    injection Read as Eq. subst i. rewrite add_unsigned. pose proof (U_range (locals s 1)).
    rewrite Z.mod_small by lia. lia.
Qed.
Lemma primitive k c s r t :
  plain c = true -> PoolSmall (heap s) ->
  U (locals s 1) + 11 <= span (heap s) ->
  step P (exec P k) c s = Ok (r,t) ->
  r = Normal /\ locals t 1 = locals s 1 /\
  Frame (heap s) (heap t) (U (locals s 1)) (U (locals s 1) + 11).
Proof.
  intros Safe Small Size Run. unfold plain in Safe. apply andb_true_iff in Safe as [Quiet Safe].
  assert (Still : locals t 1 = locals s 1).
  { pose proof (@fsound_stepExec P k c s AguaLBce.empty r t Run
      (AguaLBceFacts.holds_empty s)) as Post.
    apply (post_locals Post 1%nat). intro Member.
    unfold AguaLPendingRuleRoom.unchanged in Quiet. apply negb_true_iff in Quiet.
    assert (Hit : existsb (Nat.eqb 1) (AguaLBce.writes c) = true).
    { apply existsb_exists. exists 1%nat. exact (conj Member eq_refl). }
    rewrite Hit in Quiet. discriminate. }
  assert (Norm : r = Normal).
  { apply (AguaLPendingRuleRoom.normal_run P (exec P k) c s r t);[|exact Run].
    destruct c;try discriminate Safe;reflexivity. }
  split;[exact Norm|]. split;[exact Still|].
  destruct c as [|x e|a i e|a i e|c d|b c d|b c|
    |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];try discriminate Safe;cbn [step] in Run.
  - destruct (bind_ok Run) as [v [_ Last]]. injection Last as Signal Final.
    subst t. apply AguaLPendingRuleHistoryWindow.refl.
  - apply andb_true_iff in Safe as [A Loc]. apply Nat.eqb_eq in A. subst a.
    destruct (bind_ok Run) as [j [Read Rest]]. destruct (bind_ok Rest) as [v [_ Last]].
    destruct (bound j (words (heap s) (tier0 136)));[|discriminate].
    injection Last as Signal Final. subst t. cbn [heap setHeap].
    exact (single (heap s) j v (U (locals s 1)) (U (locals s 1)+11)
      (inside i s j Loc Read ltac:(pose proof (limit (heap s));lia))).
  - destruct (bind_ok Run) as [vs [_ Rest]].
    destruct (bind_ok Rest) as [[replies u] [Call Last]].
    injection Last as Signal Final. subst t. rewrite setLocs_heap.
    exact (reading k f vs (heap s) replies (heap u) _ _ Safe Small (as_run k f vs s replies u Call)).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation take := (AguaLPendingRuleStored.take input pins).
Local Notation Leaf := (AguaLPendingRuleRecursor.Leaf input pins).

Lemma prefix n k c rest s r t :
  skip_first n c = Some rest ->
  At "rci_rule" (Datatypes.S k) c s ->
  U (locals s 1) + 11 <= span (heap s) ->
  step P (exec P k) c s = Ok (r,t) ->
  exists u, At "rci_rule" (Datatypes.S k) rest u /\
    step P (exec P k) rest u = Ok (r,t) /\
    locals u 1 = locals s 1 /\
    Frame (heap s) (heap u) (U (locals s 1)) (U (locals s 1) + 11).
Proof.
  revert c s. induction n as [|n IH];intros c s Parsed Site Space Run.
  - cbn [skip_first] in Parsed. injection Parsed as E. subst c.
    exists s. split;[exact Site|]. split;[exact Run|].
    split;[reflexivity|apply AguaLPendingRuleHistoryWindow.refl].
  - destruct c as [|x e|a i e|a i e|c d|b c d|b c|
      |es|xs f args|e|g e|a tier i e|dest di source si len|dest di source si len|
      x source i e classes|a tier i e];try discriminate Parsed.
    cbn [skip_first] in Parsed. destruct (plain c) eqn:Safe;[|discriminate].
    cbn [step] in Run. destruct (bind_ok Run) as [[sig u] [One Tail]].
    destruct (primitive _ _ _ _ _ Safe (reached _ _ _ _ _ _ Site) Space One)
      as (Normal0 & Same & Changed). subst sig.
    assert (Room : U (locals u 1) + 11 <= span (heap u))
      by (rewrite Same;pose proof (proj1 Changed);lia).
    destruct (IH d u Parsed (@Second _ _ _ _ _ _ _ _ _ _ Site One) Room Tail)
      as (v & Path & More & Still & Writes).
    rewrite Same in Still,Writes. exists v.
    exact (conj Path (conj More (conj Still (join _ _ _ _ _ Changed Writes)))).
Qed.

Definition expressions :=
  (Seq (Call [5%nat] "rom_u64" [Var 0])
  (Seq (Call [6%nat] "erec_alloc" [Var 5])
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 6))) (Var 6))
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 7))) (Var 5))
       (Call [0%nat] "rom_exprs_to"
          [Binary BAdd (Var 0) (Const (W 8));Var 6;Var 5]))))).
Definition vectors :=
  (Seq (Call [5%nat] "rom_u64" [Var 0])
  (Seq (Call [6%nat] "erec_alloc" [Var 5])
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 4))) (Var 6))
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 5))) (Var 5))
  (Seq (Call [0%nat] "rci_lvls_to" [Binary BAdd (Var 0) (Const (W 8));Var 6;Var 5])
    expressions))))).
Definition suffix :=
  (Seq (Call [2%nat;0%nat] "rom_expr" [Var 0])
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 8))) (Var 2))
       (Return [Var 0]))).
Definition optional :=
  Seq (Ite (Compare AguaL.Eq (Var 4) (Const (W 1))) vectors Skip) suffix.
Definition initialize :=
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 5))) (Const (W 0)))
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 6))) (Const (W 0)))
  (Seq (St64 136 (Binary BAdd (Var 1) (Const (W 7))) (Const (W 0)))
    optional))).

Local Transparent W U.
Lemma parsed : skip_first 14 (body AguaCheckerSourceFn1384) = Some initialize.
Proof. reflexivity. Qed.
Lemma vectors_normal : AguaLPendingRuleRoom.normal vectors = true.
Proof. reflexivity. Qed.
Local Opaque W U.
Local Opaque expressions vectors suffix optional initialize.

Definition Placed m q cut :=
  cell m q 5 <> W 0 ->
  cut <= U (cell m q 4) /\
  U (cell m q 4) + U (cell m q 5) <= span m /\
  Leaf m (cell m q 4) (cell m q 5).

Lemma leaf_later m t d n :
  Leaf m d n -> AguaLPendingRuleStartFill.Same m t d n -> Leaf t d n.
Proof.
  intros Origin Same.
  destruct Origin as [k es s src d n vs u previous Site Args Call Keep0
    |k es s src d n u previous Site Args Call Keep0].
  - exact (AguaLPendingRuleRecursor.FromRom input pins k es s src d n vs u t
      Site Args Call (AguaLPendingRuleCopies.compose _ _ _ _ _ Keep0 Same)).
  - exact (AguaLPendingRuleRecursor.FromNested input pins k es s src d n u t
      Site Args Call (AguaLPendingRuleCopies.compose _ _ _ _ _ Keep0 Same)).
Qed.

Lemma retain m t q l r cut :
  Frame m t l r -> U q + 6 <= l -> U q + 6 <= span m -> r <= cut ->
  Placed m q cut -> Placed t q cut.
Proof.
  intros [Growth Cells] Early Space Late Row.
  assert (Read : forall j, 0 <= j <= 5 -> cell t q j = cell m q j).
  { intros j Offset. unfold cell. apply Cells;
      rewrite AguaLPendingBlockRecord.offset by (pose proof (limit m);lia);lia. }
  unfold Placed. rewrite (Read 4 ltac:(lia)),(Read 5 ltac:(lia)).
  intro Many. destruct (Row Many) as (Lo & High & Origin).
  split;[exact Lo|]. split;[lia|].
  assert (Same : AguaLPendingRuleStartFill.Same m t (cell m q 4) (cell m q 5)).
  { intros j Index. apply Cells;
      rewrite (AguaLErecStoredFields.address _ _ _ Index) by (pose proof (limit m);lia);lia. }
  exact (leaf_later _ _ _ _ Origin Same).
Qed.
Local Tactic Notation "next_rom_call" ident(Site) ident(Body) ident(vs) ident(m) ident(Run) :=
  let args := fresh "romLocalargs" in let Read := fresh "romLocalRead" in
  let Actual := fresh "romLocalActual" in let Path := fresh "romLocalPath" in let Tail := fresh "romLocalTail" in
  destruct (AguaLPendingRuleRomCi.call input pins _ _ _ _ _ _ _ _ _ Site Body) as (args & vs & m & Read & Run & Path & Tail);
  clear Site Body;
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl] in Read;
  injection Read as Actual;subst args;
  cbn [heap setLocs setLoc locals] in Run,Path,Tail;
  rename Path into Site;rename Tail into Body.
Local Tactic Notation "next_rom_store" ident(Site) ident(Body) ident(Slot) :=
  let i := fresh "romLocali" in let v := fresh "romLocalv" in
  let X := fresh "romLocalX" in let Y := fresh "romLocalY" in
  let Path := fresh "romLocalPath" in let Tail := fresh "romLocalTail" in
  let Addr := fresh "romLocalAddr" in let Value := fresh "romLocalValue" in
  destruct (AguaLPendingRuleRomCi.put input pins _ _ _ _ _ _ _ _ Site Body) as (i & v & X & Y & Slot & Path & Tail);
  clear Site Body;
  cbn [evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl] in X,Y;
  injection X as Addr;subst i;injection Y as Value;subst v;
  cbn [heap setLocs setLoc locals] in Slot,Path,Tail;
  rename Path into Site;rename Tail into Body.

Local Transparent expressions.
Lemma expressions_frame k s t :
  At "rci_rule" (Datatypes.S k) expressions s ->
  U (locals s 1) + 11 <= span (heap s) ->
  step P (exec P k) expressions s = Ok (Normal,t) ->
  locals t 1 = locals s 1 /\
  Frame (heap s) (heap t) (U (locals s 1) + 6) (U (locals s 1) + 8).
Proof.
  intros Site Space Body. pose proof (reached _ _ _ _ _ _ Site) as Small.
  unfold expressions in Site,Body.
  next_rom_call Site Body counts m1 Read.
  pose proof (reading k "rom_u64" _ _ _ _ (U (locals s 1) + 6) (U (locals s 1) + 8)
    eq_refl Small Read) as A.
  pose proof (proj1 A) as Growth.
  pose proof (reached _ _ _ _ _ _ Site) as Mid. cbn [heap] in Mid.
  next_rom_call Site Body bases m2 Alloc.
  next_rom_store Site Body Slot6. next_rom_store Site Body Slot7.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Body) as
    (args & replies & u & Args & Run & Last).
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl] in Args.
  injection Args as Values. subst args t.
  split.
  - cbn [setLocs setLoc locals Nat.eqb]. rewrite (@invoke_locals _ _ _ _ _ _ _ Run). reflexivity.
  - rewrite setLocs_heap.
    destruct (piece k "rom_exprs_to" (add (locals s 0) (W 8)) m1 (locals s 1) 6
      (hd (W 0) counts) bases m2 replies (heap u)
      ltac:(lia) ltac:(lia) Mid Alloc (conj Slot6 Slot7)
      (or_intror eq_refl) (as_run _ _ _ _ _ _ Run)) as [B _].
    replace (U (locals s 1) + 6 + 2) with (U (locals s 1) + 8) in B by lia.
    exact (join _ _ _ _ _ A B).
Qed.

Local Opaque expressions.
Local Transparent vectors.
Lemma two k s t cut :
  At "rci_rule" (Datatypes.S k) vectors s ->
  U (locals s 1) + 11 <= cut -> cut <= span (heap s) ->
  step P (exec P k) vectors s = Ok (Normal,t) ->
  locals t 1 = locals s 1 /\
  Frame (heap s) (heap t) (U (locals s 1)) (U (locals s 1) + 11) /\
  Placed (heap t) (locals s 1) cut.
Proof.
  intros Site Space Earlier Body. pose proof (reached _ _ _ _ _ _ Site) as Small.
  unfold vectors in Site,Body.
  next_rom_call Site Body counts m1 Read.
  pose proof (reading k "rom_u64" _ _ _ _ (U (locals s 1)) (U (locals s 1) + 11)
    eq_refl Small Read) as A.
  pose proof (proj1 A) as Growth.
  pose proof (reached _ _ _ _ _ _ Site) as Mid. cbn [heap] in Mid.
  next_rom_call Site Body bases m2 Alloc.
  next_rom_store Site Body Slot4. next_rom_store Site Body Slot5.
  destruct (take _ _ _ _ _ _ _ _ _ Site Body)
    as (args & replies & u & Path & Args & Run & Later & Tail).
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl] in Args.
  injection Args as Values. subst args.
  destruct (piece k "rci_lvls_to" (add (locals s 0) (W 8)) m1 (locals s 1) 4
    (hd (W 0) counts) bases m2 replies (heap u)
    ltac:(lia) ltac:(lia) Mid Alloc (conj Slot4 Slot5)
    (or_introl eq_refl) (as_run _ _ _ _ _ _ Run)) as (B & Base & Count & Lo & Hi).
  change (cell (heap u) (locals s 1) 5 = hd (W 0) counts) in Count.
  pose proof (proj1 B) as Growth2.
  assert (Placed0 : Placed (heap u) (locals s 1) cut).
  { unfold Placed. rewrite Base,Count. intro Many.
    split;[lia|]. split;[exact Hi|].
    refine (AguaLPendingRuleRecursor.FromRom input pins k _ _ (add (locals s 0) (W 8))
      (hd (W 0) bases) (hd (W 0) counts) replies u (heap u) Path _ Run _);
      [reflexivity|intros j Index;reflexivity]. }
  assert (Unchanged : locals (setLocs u [0%nat] replies) 1 = locals s 1).
  { cbn [setLocs setLoc locals Nat.eqb]. rewrite (@invoke_locals _ _ _ _ _ _ _ Run). reflexivity. }
  destruct (expressions_frame _ _ _ Later
    ltac:(rewrite Unchanged,setLocs_heap;lia) Tail) as [Same C].
  rewrite Unchanged in Same,C. rewrite setLocs_heap in C.
  split;[exact Same|]. split.
  - refine (join _ _ _ _ _ A (join m1 (heap u) _ _ _ _ _)).
    + eapply widen;[exact B|lia|lia].
    + eapply widen;[exact C|lia|lia].
  - exact (retain _ _ (locals s 1) _ _ cut C ltac:(lia) ltac:(lia) ltac:(lia) Placed0).
Qed.

Local Opaque vectors.
Local Transparent suffix.
Lemma finish k s sig t :
  At "rci_rule" (Datatypes.S k) suffix s ->
  U (locals s 1) + 11 <= span (heap s) ->
  step P (exec P k) suffix s = Ok (sig,t) ->
  Frame (heap s) (heap t) (U (locals s 1) + 8) (U (locals s 1) + 9).
Proof.
  intros Site Space Body. pose proof (reached _ _ _ _ _ _ Site) as Small.
  pose proof (limit (heap s)) as Max.
  unfold suffix in Site,Body.
  next_rom_call Site Body expr m1 Read.
  pose proof (reading k "rom_expr" _ _ _ _ (U (locals s 1) + 8) (U (locals s 1) + 9)
    eq_refl Small Read) as A.
  next_rom_store Site Body Slot.
  cbn [step evalArgs evalE bind] in Body. injection Body as Signal Done. subst t.
  refine (join _ _ _ _ _ A _). cbn [heap].
  apply single. rewrite AguaLPendingBlockRecord.offset by lia. lia.
Qed.

Local Opaque suffix.
Local Transparent optional.
Lemma branches k s sig t cut :
  At "rci_rule" (Datatypes.S k) optional s ->
  U (locals s 1) + 11 <= cut -> cut <= span (heap s) ->
  cell (heap s) (locals s 1) 5 = W 0 ->
  step P (exec P k) optional s = Ok (sig,t) ->
  Frame (heap s) (heap t) (U (locals s 1)) (U (locals s 1) + 11) /\
  Placed (heap t) (locals s 1) cut.
Proof.
  intros Site Space Earlier Zero Body. unfold optional in Site,Body.
  cbn [step] in Body. destruct (bind_ok Body) as [[r u] [Test Last]].
  assert (Decision : r = Normal /\ locals u 1 = locals s 1 /\
    Frame (heap s) (heap u) (U (locals s 1)) (U (locals s 1) + 11) /\
    Placed (heap u) (locals s 1) cut).
  { destruct (bind_ok Test) as [yes [Guard Run]]. destruct yes.
    - pose proof (AguaLPendingRuleRoom.normal_run _ _ _ _ _ _ vectors_normal Run) as Normal0.
      subst r. split;[reflexivity|].
      exact (two _ _ _ cut
        (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Site) Guard)
        Space Earlier Run).
    - cbn [step] in Run. injection Run as Signal Done. subst r u.
      split;[reflexivity|]. split;[reflexivity|].
      split;[apply AguaLPendingRuleHistoryWindow.refl|]. intro Many. contradiction. }
  destruct Decision as (Normal0 & Same & A & Row).
  subst r. pose proof (proj1 A) as Growth.
  pose proof (finish _ _ _ _ (@Second _ _ _ _ _ _ _ _ _ _ Site Test)
    ltac:(rewrite Same;lia) Last) as B. rewrite Same in B.
  split.
  - refine (join _ _ _ _ _ A _). eapply widen;[exact B|lia|lia].
  - exact (retain _ _ (locals s 1) _ _ cut B ltac:(lia) ltac:(lia) ltac:(lia) Row).
Qed.

Local Opaque optional.
Local Transparent initialize.
Lemma zeroed k s r t cut :
  At "rci_rule" (Datatypes.S k) initialize s ->
  U (locals s 1) + 11 <= cut -> cut <= span (heap s) ->
  step P (exec P k) initialize s = Ok (r,t) ->
  Frame (heap s) (heap t) (U (locals s 1)) (U (locals s 1) + 11) /\
  Placed (heap t) (locals s 1) cut.
Proof.
  intros Site Space Earlier Body. unfold initialize in Site,Body.
  next_rom_store Site Body Slot5. next_rom_store Site Body Slot6.
  next_rom_store Site Body Slot7.
  pose proof (limit (heap s)) as Max.
  set (q := locals s 1) in *.
  set (a := touch (heap s) q 5 (W 0)).
  set (b := touch a q 6 (W 0)).
  set (c := touch b q 7 (W 0)).
  assert (Written : Frame (heap s) c (U q) (U q + 11)).
  { refine (join _ a _ _ _ _ (join a b _ _ _ _ _)).
    all: cbv beta delta [c b a touch];apply single;rewrite AguaLPendingBlockRecord.offset by lia;lia. }
  assert (Zero : cell c q 5 = W 0).
  { unfold cell,c,b,a,touch.
    repeat (rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.separate;lia)).
    exact (read_word_here _ _ _ _ Slot5). }
  pose proof (proj1 Written) as Growth.
  destruct (branches _ _ _ _ cut Site Space
    ltac:(change (cut <= span c);lia) Zero Body) as [A Row].
  exact (conj (join _ _ _ _ _ Written A) Row).
Qed.

Theorem rule fuel src q m values t cut :
  At "rci_rule" fuel (body AguaCheckerSourceFn1384) (State m (localsInit [src;q])) ->
  run P fuel "rci_rule" [src;q] m = Ok (values,t) ->
  U q + 11 <= cut -> cut <= span m ->
  Frame m t (U q) (U q + 11) /\ Placed t q cut.
Proof.
  intros Site Run Space Earlier.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleRoom.rule_code
    (from_run _ _ _ _ _ _ Run)) as (r & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  destruct (prefix _ _ _ _ _ _ _ parsed Site
    ltac:(cbn [locals localsInit nth heap];lia) Body)
    as (s & Path & Suffix & Same & A).
  cbn [locals localsInit nth heap] in Same,A. pose proof (proj1 A) as Growth.
  destruct (zeroed _ _ _ _ cut Path ltac:(rewrite Same;exact Space) ltac:(lia) Suffix)
    as [B Row]. rewrite Same in B,Row.
  exact (conj (join _ _ _ _ _ A B) Row).
Qed.
End Loaded.
End AguaLPendingRuleRomRow.
Print Assumptions ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.pair_frame
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.pair_read
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.reading
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.piece
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.inside
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.primitive
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.prefix
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.parsed
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.vectors_normal
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.leaf_later
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.retain
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.expressions_frame
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.two
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.finish
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.branches
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.zeroed
  ConLeche.AguaLPendingRuleRomRow.AguaLPendingRuleRomRow.rule.
