(** Read back the returned rci_ci pointer from the real guarded
    allocation and stores. Non-recursor tags rule out the recursor
    case. A recursor gets its two descriptor fields from the actual
    allocation and guards. Only the traversal of those descriptors
    remains an input. *)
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
  AguaCheckerSourcePart043 AguaLPendingRuleRomSpan.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRomCi.
Local Notation P := AguaCheckerSourceProgram.

Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.
Local Notation reached := AguaLPendingRuleHistoryAllocation.reached.
Local Opaque AguaCheckerSourceProgram W U add sub mul abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Local Notation below := AguaLPendingRuleRomSpan.below.
Local Notation bigger := AguaLPendingRuleRomSpan.bigger.
Local Notation adequate := AguaLPendingRomCi.adequate.

Definition Tagged m p tag n :=
  PoolSmall m /\ U p + n <= span m /\ readWord m (tier0 136) p = tag.

Lemma stable_tag k f args m vs t p tag n :
  AguaLPendingDeclSafe.stable f = true -> 1 <= n -> Tagged m p tag n ->
  run P k f args m = Ok (vs,t) -> Tagged t p tag n.
Proof.
  intros Safe Positive (Small & Space & Tag) Run.
  pose proof (AguaLPendingRomCv.stable_run _ _ _ _ _ _ _ Safe (initial m Small) Run) as Kept.
  destruct (kept m t 0 0 Kept) as [Growth Cells].
  split;[exact (proj1 Kept)|]. split;[lia|].
  rewrite (Cells p ltac:(lia) ltac:(lia)). exact Tag.
Qed.
Lemma store_tag m p tag n i v :
  Tagged m p tag n -> 1 <= i < n ->
  Tagged (set64 m (tier0 136) (add p (W i)) v) p tag n.
Proof.
  intros (Small & Space & Tag) Bounds. pose proof (limit m).
  split;[unfold PoolSmall; rewrite size_set64; exact Small|].
  split;[rewrite AguaLPendingRuleNested.unchanged;exact Space|].
  rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.distinct;lia).
  exact Tag.
Qed.

Lemma old_room m p i w :
  1 <= i -> 0 <= w -> U p + i + w <= span m ->
  Room (below m (U p + 1)) (add p (W i)) w.
Proof.
  intros Pos Width Space. pose proof (U_range p). pose proof (limit m).
  unfold Room. rewrite AguaLPendingRuleRomSpan.cut_length by lia.
  rewrite AguaLPendingBlockRecord.offset by lia. lia.
Qed.
Lemma old_tag m t p tag n :
  1 <= n -> Tagged m p tag n ->
  Keep (below m (U p + 1)) t -> span m <= span t ->
  Tagged t p tag n.
Proof.
  intros Width (_ & Space & Tag) Kept Growth. pose proof (U_range p).
  split;[exact (proj1 Kept)|]. split;[lia|].
  rewrite (proj2 (AguaLPendingRuleRomSpan.cells m (U p + 1) t ltac:(lia) Kept) p ltac:(lia)).
  exact Tag.
Qed.
Lemma cv k src m vs t p tag n :
  5 <= n -> Tagged m p tag n ->
  run P k "rci_cv" [src;add p (W 1)] m = Ok (vs,t) -> Tagged t p tag n.
Proof.
  intros Width Start Run. pose proof (proj1 Start) as Small.
  pose proof (proj1 (proj2 Start)) as Space.
  apply (old_tag m);[lia|exact Start| |].
  - exact (AguaLPendingRomCv.header _ k _ _ (State m (localsInit [])) _ _
      (AguaLPendingRuleRomSpan.start m (U p + 1) Small)
      (old_room m p 1 4 ltac:(lia) ltac:(lia) ltac:(lia)) (from_run _ _ _ _ _ _ Run)).
  - exact (proj2 (bigger k "rci_cv" [src;add p (W 1)] _ _ _ eq_refl Small Run)).
Qed.
Lemma caps k src m vs t p tag n :
  20 <= n -> Tagged m p tag n ->
  run P k "rci_caps" [src;add p (W 5)] m = Ok (vs,t) -> Tagged t p tag n.
Proof.
  intros Width Start Run. pose proof (proj1 Start) as Small.
  pose proof (proj1 (proj2 Start)) as Space.
  apply (old_tag m);[lia|exact Start| |].
  - exact (AguaLPendingRomCaps.caps _ k _ _ (State m (localsInit [])) _ _
      (AguaLPendingRuleRomSpan.start m (U p + 1) Small)
      (old_room m p 5 15 ltac:(lia) ltac:(lia) ltac:(lia)) (from_run _ _ _ _ _ _ Run)).
  - exact (proj2 (bigger k "rci_caps" [src;add p (W 5)] _ _ _ eq_refl Small Run)).
Qed.
Lemma new_tag k m width vs t tag :
  PoolSmall m -> run P k "erec_alloc" [width] m = Ok (vs,t) ->
  bound (hd (W 0) vs) (words t (tier0 136)) = true ->
  Tagged (set64 t (tier0 136) (hd (W 0) vs) tag) (hd (W 0) vs) tag (U width).
Proof.
  intros Small Run Bound.
  pose proof (proj2 (AguaLPendingRuleRecursor.reservation k m width vs t Small Run)) as Top.
  split.
  - unfold PoolSmall. rewrite size_set64.
    exact (call_pool _ _ _ _ _ _ _ (from_run _ _ _ _ _ _ Run) Small).
  - split;[rewrite AguaLPendingRuleNested.unchanged;lia|now apply read_word_here].
Qed.

(** Name subterms for the two paths through the tag tests. *)
Definition recursor :=
  (Seq (Call [5%nat] "rom_u64" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 5))) (Var 5))
  (Seq (Call [5%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 8)))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 6))) (Var 5))
  (Seq (Call [6%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 16)))])
  (Seq (Call [7%nat] "erec_alloc" [(Binary BMul (Const (W 11)) (Var 6))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 7))) (Var 7))
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 8))) (Var 6))
  (Seq (Call [0%nat] "rci_rules_to" [(Binary BAdd (Var 0) (Const (W 24)));(Var 7);(Var 6)])
       (Return [(Var 3);(Var 0)])))))))))).

Definition dispatch :=
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 1)))
  (Seq (Call [4%nat;0%nat] "rom_expr" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 5))) (Var 4))
  (Seq (Call [5%nat] "rom_u64" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 6))) (Var 5))
  (Seq (Call [5%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 8)))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 7))) (Var 5))
       (Return [(Var 3);(Binary BAdd (Var 0) (Const (W 16)))]))))))) Skip)
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 3)))
  (Seq (Call [0%nat] "rci_caps" [(Var 0);(Binary BAdd (Var 3) (Const (W 5)))])
       (Return [(Var 3);(Var 0)])) Skip)
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 4)))
  (Seq (Call [5%nat] "rom_u64" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 5))) (Var 5))
  (Seq (Call [5%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 8)))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 6))) (Var 5))
       (Return [(Var 3);(Binary BAdd (Var 0) (Const (W 16)))]))))) Skip)
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 5)))
    recursor Skip)
       (Return [(Var 3);(Var 0)]))))).

Lemma split_record :
  AguaLPendingRomCi.writeRecord =
  (Seq (Call [3%nat] "erec_alloc" [(Var 2)])
  (Seq (St64 136 (Var 3) (Var 1))
  (Seq (Call [0%nat] "rci_cv" [(Var 0);(Binary BAdd (Var 3) (Const (W 1)))])
    dispatch))).
Proof. reflexivity. Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Each := AguaLPendingRuleHistoryTables.Each.
Local Notation Ready := (AguaLPendingRuleCopies.Ready input pins).
Local Notation take := (AguaLPendingRuleStored.take input pins).

Lemma other m p tag n :
  1 <= n -> X64Words.eqb tag (W 5) = false -> Tagged m p tag n -> Fits m p.
Proof.
  intros Pos Different (_ & Room & Read).
  apply (AguaLPendingRuleHeaders.other input pins m p tag);[lia|exact Read|].
  intro Same. now rewrite Same,X64Words.eqb_refl in Different.
Qed.

Lemma nonrec k s sig t :
  adequate (locals s 1) (locals s 2) ->
  Tagged (heap s) (locals s 3) (locals s 1) (U (locals s 2)) ->
  X64Words.eqb (locals s 1) (W 5) = false ->
  step P (exec P k) dispatch s = Ok (sig,t) ->
  Fits (heap t) (hd (W 0) (retVal sig)).
Proof.
  intros (Base & One & Three & Four & _) Start Diff Body.
  unfold dispatch in Body. reduce_body Body.
  destruct (X64Words.eqb (locals s 1) (W 1)) eqn:Tag1; reduce_body Body.
  { assert (Enough : 8 <= U (locals s 2)) by (apply One; first [exact Tag1|reflexivity]).
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "rom_expr" [locals s 0] (heap s))
      as [[expr m4]|err] eqn:Read4; reduce_body Body; [|discriminate].
    pose proof (stable_tag k "rom_expr" _ _ _ _ _ _ (U (locals s 2)) eq_refl ltac:(lia) Start Read4) as K4.
    destruct (bound (add (locals s 3) (W 5)) (words m4 (tier0 136))); reduce_body Body; [|discriminate].
    set (m5 := set64 m4 (tier0 136) (add (locals s 3) (W 5)) (hd (W 0) expr)) in Body.
    pose proof (store_tag m4 (locals s 3) _ _ 5 (hd (W 0) expr) K4 ltac:(lia)) as K5.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run P k "rom_u64" [hd (W 0) (tl expr)] m5)
      as [[w0 m6]|err] eqn:Read6; reduce_body Body; [|discriminate].
    pose proof (stable_tag k "rom_u64" _ _ _ _ _ _ (U (locals s 2)) eq_refl ltac:(lia) K5 Read6) as K6.
    destruct (bound (add (locals s 3) (W 6)) (words m6 (tier0 136))); reduce_body Body; [|discriminate].
    set (m7 := set64 m6 (tier0 136) (add (locals s 3) (W 6)) (hd (W 0) w0)) in Body.
    pose proof (store_tag m6 (locals s 3) _ _ 6 (hd (W 0) w0) K6 ltac:(lia)) as K7.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run P k "rom_u64" [add (hd (W 0) (tl expr)) (W 8)] m7)
      as [[w1 m8]|err] eqn:Read8; reduce_body Body; [|discriminate].
    pose proof (stable_tag k "rom_u64" _ _ _ _ _ _ (U (locals s 2)) eq_refl ltac:(lia) K7 Read8) as K8.
    destruct (bound (add (locals s 3) (W 7)) (words m8 (tier0 136))); reduce_body Body; [|discriminate].
    pose proof (store_tag m8 (locals s 3) _ _ 7 (hd (W 0) w1) K8 ltac:(lia)) as K9.
    injection Body as Signal Done. subst sig t.
    exact (other _ _ _ (U (locals s 2)) ltac:(lia) Diff K9). }
  destruct (X64Words.eqb (locals s 1) (W 3)) eqn:Tag3; reduce_body Body.
  { assert (Enough : 20 <= U (locals s 2)) by (apply Three; first [exact Tag3|reflexivity]).
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "rci_caps" [locals s 0;add (locals s 3) (W 5)] (heap s))
      as [[results m4]|err] eqn:Read4; reduce_body Body; [|discriminate].
    pose proof (caps _ _ _ _ _ _ _ _ Enough Start Read4) as K4.
    injection Body as Signal Done. subst sig t.
    exact (other _ _ _ (U (locals s 2)) ltac:(lia) Diff K4). }
  destruct (X64Words.eqb (locals s 1) (W 4)) eqn:Tag4; reduce_body Body.
  { assert (Enough : 7 <= U (locals s 2)) by (apply Four; first [exact Tag4|reflexivity]).
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "rom_u64" [locals s 0] (heap s))
      as [[w0 m4]|err] eqn:Read4; reduce_body Body; [|discriminate].
    pose proof (stable_tag k "rom_u64" _ _ _ _ _ _ (U (locals s 2)) eq_refl ltac:(lia) Start Read4) as K4.
    destruct (bound (add (locals s 3) (W 5)) (words m4 (tier0 136))); reduce_body Body; [|discriminate].
    set (m5 := set64 m4 (tier0 136) (add (locals s 3) (W 5)) (hd (W 0) w0)) in Body.
    pose proof (store_tag m4 (locals s 3) _ _ 5 (hd (W 0) w0) K4 ltac:(lia)) as K5.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run P k "rom_u64" [add (locals s 0) (W 8)] m5)
      as [[w1 m6]|err] eqn:Read6; reduce_body Body; [|discriminate].
    pose proof (stable_tag k "rom_u64" _ _ _ _ _ _ (U (locals s 2)) eq_refl ltac:(lia) K5 Read6) as K6.
    destruct (bound (add (locals s 3) (W 6)) (words m6 (tier0 136))); reduce_body Body; [|discriminate].
    pose proof (store_tag m6 (locals s 3) _ _ 6 (hd (W 0) w1) K6 ltac:(lia)) as K7.
    injection Body as Signal Done. subst sig t.
    exact (other _ _ _ (U (locals s 2)) ltac:(lia) Diff K7). }
  rewrite Diff in Body. reduce_body Body.
  injection Body as Signal Done. subst sig t. exact (other _ _ _ (U (locals s 2)) ltac:(lia) Diff Start).
Qed.

(** The next three rules retain an actual path for each of the
    intervening assignments, calls and stores. The caller's locals
    stay available upon return from a helper. *)
Lemma assign owner k x e rest s r t value :
  At owner (Datatypes.S k) (Seq (Assign x e) rest) s ->
  step P (exec P k) (Seq (Assign x e) rest) s = Ok (r,t) ->
  evalE e s = Ok value ->
  At owner (Datatypes.S k) rest (setLoc s x value) /\
  step P (exec P k) rest (setLoc s x value) = Ok (r,t).
Proof.
  intros Path Run Read. split.
  - refine (@Second _ _ _ _ _ _ _ _ _ _ Path _). cbn [step]. rewrite Read. reflexivity.
  - cbn [step] in Run. rewrite Read in Run. exact Run.
Qed.
Lemma call owner k outputs f es rest s r t :
  At owner (Datatypes.S k) (Seq (Call outputs f es) rest) s ->
  step P (exec P k) (Seq (Call outputs f es) rest) s = Ok (r,t) ->
  exists args vs m, evalArgs es s = Ok args /\ run P k f args (heap s) = Ok (vs,m) /\
    At owner (Datatypes.S k) rest (setLocs (State m (locals s)) outputs vs) /\
    step P (exec P k) rest (setLocs (State m (locals s)) outputs vs) = Ok (r,t).
Proof.
  intros Site Run.
  destruct (take _ _ _ _ _ _ _ _ _ Site Run)
    as (args & vs & u & _ & Read & Invoke & Path & Tail).
  rewrite invoke_from_run in Invoke.
  destruct (run P k f args (heap s)) as [[reply m]|err] eqn:Go;[|discriminate].
  injection Invoke as Values Last. subst reply u.
  exists args,vs,m. split;[exact Read|]. split;[first [exact Go|reflexivity]|].
  exact (conj Path Tail).
Qed.
Lemma put owner k x y rest s r t :
  At owner (Datatypes.S k) (Seq (St64 136 x y) rest) s ->
  step P (exec P k) (Seq (St64 136 x y) rest) s = Ok (r,t) ->
  exists i v, evalE x s = Ok i /\ evalE y s = Ok v /\
    bound i (words (heap s) (tier0 136)) = true /\
    At owner (Datatypes.S k) rest (State (set64 (heap s) (tier0 136) i v) (locals s)) /\
    step P (exec P k) rest (State (set64 (heap s) (tier0 136) i v) (locals s)) = Ok (r,t).
Proof.
  intros Site Run. destruct (AguaLPendingRuleHeaders.write_field _ _ _ _ _ _ _ Run)
    as (i & v & X & Y & Bound & Tail).
  exists i,v. split;[exact X|]. split;[exact Y|]. split;[exact Bound|].
  split;[|exact Tail]. refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
  cbn [step]. rewrite X. cbn [bind]. rewrite Y. cbn [bind]. rewrite Bound. reflexivity.
Qed.
Lemma bypass k tag branch rest s r t :
  At "rci_ci" (Datatypes.S k)
    (Seq (Ite (Compare AguaL.Eq (Var 1) (Const tag)) branch Skip) rest) s ->
  step P (exec P k) (Seq (Ite (Compare AguaL.Eq (Var 1) (Const tag)) branch Skip) rest) s =
    Ok (r,t) -> X64Words.eqb (locals s 1) tag = false ->
  At "rci_ci" (Datatypes.S k) rest s /\ step P (exec P k) rest s = Ok (r,t).
Proof.
  intros Site Run E. split.
  - refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
    cbn [step evalC evalCmp evalE bind]. rewrite E. reflexivity.
  - cbn [step evalC evalCmp evalE bind] in Run. rewrite E in Run. exact Run.
Qed.

Local Tactic Notation "next_rom_call" ident(Site) ident(Body) ident(vs) ident(m) ident(Run) :=
  let args := fresh "romLocalargs" in let Read := fresh "romLocalRead" in
  let Actual := fresh "romLocalActual" in let Path := fresh "romLocalPath" in let Tail := fresh "romLocalTail" in
  destruct (call _ _ _ _ _ _ _ _ _ Site Body) as (args & vs & m & Read & Run & Path & Tail);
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
  destruct (put _ _ _ _ _ _ _ _ Site Body) as (i & v & X & Y & Slot & Path & Tail);
  clear Site Body;
  cbn [evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl] in X,Y;
  injection X as Addr;subst i;injection Y as Value;subst v;
  cbn [heap setLocs setLoc locals] in Slot,Path,Tail;
  rename Path into Site;rename Tail into Body.

(** Only active, nested rows require a level-vector leaf. At this
    point the size and the destination are fixed by the real allocation. *)
Definition Rows := forall k es s src d n replies t,
  At "rci_ci" (Datatypes.S k) (Call [0%nat] "rci_rules_to" es) s ->
  evalArgs es s = Ok [src;d;n] ->
  U d + 11 * U n = span (heap s) ->
  invoke P (exec P k) "rci_rules_to" [src;d;n] s = Ok (replies,t) ->
  Each (Ready (heap t) (span (heap t))) d n.

Lemma returned k es s src p d n replies t :
  Rows ->
  U p + 9 <= U d ->
  span (heap s) = U d + U (mul (W 11) n) ->
  cell (heap s) p 7 = d -> cell (heap s) p 8 = n ->
  At "rci_ci" (Datatypes.S k) (Call [0%nat] "rci_rules_to" es) s ->
  evalArgs es s = Ok [src;d;n] ->
  invoke P (exec P k) "rci_rules_to" [src;d;n] s = Ok (replies,t) ->
  Fits (heap t) p.
Proof.
  intros All Earlier Top Base Count Site Args Run.
  pose proof (reached _ _ _ _ _ _ Site) as Small.
  pose proof (as_run _ _ _ _ _ _ Run) as Exec.
  rewrite (AguaLPendingRuleRomSpan.exact_product _ _ _ _ _ _ _ Small Exec) in Top.
  pose proof (proj2 (bigger k "rci_rules_to" [src;d;n] _ _ _ eq_refl Small Exec)) as Grow.
  pose proof (U_range p). pose proof (U_range n). pose proof (limit (heap s)).
  assert (Active : 0 <= U p + 9 <= span (heap s)) by lia.
  pose proof (AguaLPendingRomRule.rules_kept _ k src d n s replies t
    (AguaLPendingRuleRomSpan.start _ (U p + 9) Small)
    ltac:(rewrite AguaLPendingRuleRomSpan.cut_length by exact Active;exact Earlier)
    Run) as Preserve.
  pose proof (proj2 (AguaLPendingRuleRomSpan.cells _ _ _ Active Preserve)) as Old.
  assert (Read : forall j, 0 <= j <= 8 -> cell (heap t) p j = cell (heap s) p j).
  { intros j J. unfold cell. apply Old. rewrite AguaLPendingBlockRecord.offset by lia. lia. }
  split;[lia|]. intro Tag. apply AguaLPendingRuleRecursor.Seed.
  unfold AguaLPendingRuleRecursor.Native.
  rewrite (Read 7 ltac:(lia)), (Read 8 ltac:(lia)), Base,Count.
  split;[lia|]. intro Nonempty. split;[lia|].
  exact (All _ _ _ _ _ _ _ _ Site Args (eq_sym Top) Run).
Qed.

Lemma filled m p d n :
  U p + 9 <= U d -> U d <= span m ->
  bound (add p (W 7)) (words m (tier0 136)) = true ->
  bound (add p (W 8))
    (words (set64 m (tier0 136) (add p (W 7)) d) (tier0 136)) = true ->
  let after := set64 (set64 m (tier0 136) (add p (W 7)) d)
    (tier0 136) (add p (W 8)) n in
  cell after p 7 = d /\ cell after p 8 = n.
Proof.
  intros Early InRange A B. cbv zeta. unfold cell. pose proof (limit m).
  split.
  - rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.separate;lia).
    now apply read_word_here.
  - now apply read_word_here.
Qed.

Lemma record_tail k s sig t :
  Rows -> 9 <= U (locals s 2) ->
  Tagged (heap s) (locals s 3) (locals s 1) (U (locals s 2)) ->
  At "rci_ci" (Datatypes.S k) recursor s ->
  step P (exec P k) recursor s = Ok (sig,t) ->
  sig <> Normal /\ Fits (heap t) (hd (W 0) (retVal sig)).
Proof.
  intros All Width Start Site Body. unfold recursor in Site,Body.
  next_rom_call Site Body w0 m1 Run1.
  pose proof (stable_tag k "rom_u64" _ _ _ _ _ _ (U (locals s 2))
    eq_refl ltac:(lia) Start Run1) as K1.
  next_rom_store Site Body Slot5.
  pose proof (store_tag m1 (locals s 3) _ _ 5 (hd (W 0) w0) K1 ltac:(lia)) as K2.
  next_rom_call Site Body w1 m3 Run3.
  pose proof (stable_tag k "rom_u64" _ _ _ _ _ _ (U (locals s 2))
    eq_refl ltac:(lia) K2 Run3) as K3.
  next_rom_store Site Body Slot6.
  pose proof (store_tag m3 (locals s 3) _ _ 6 (hd (W 0) w1) K3 ltac:(lia)) as K4.
  next_rom_call Site Body counts m5 Run5.
  pose proof (stable_tag k "rom_u64" _ _ _ _ _ _ (U (locals s 2))
    eq_refl ltac:(lia) K4 Run5) as K5.
  next_rom_call Site Body bases m6 Alloc.
  destruct (AguaLPendingRuleRecursor.reservation _ _ _ _ _ (proj1 K5) Alloc)
    as [Lower Top].
  next_rom_store Site Body Slot7. next_rom_store Site Body Slot8.
  destruct (take _ _ _ _ _ _ _ _ _ Site Body)
    as (args & vs & u & Path & Read & Invoke & _ & Last).
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl] in Read.
  injection Read as Actual. subst args.
  cbn [step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl] in Last.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Invoke) in Last.
  cbn [locals Nat.eqb hd tl] in Last.
  injection Last as Signal Done. subst sig t. split;[discriminate|].
  cbn [retVal heap locals Nat.eqb hd tl].
  pose proof (proj1 (proj2 K5)) as Space.
  pose proof (U_range (mul (W 11) (hd (W 0) counts))).
  assert (Earlier : U (locals s 3) + 9 <= U (hd (W 0) bases)) by lia.
  destruct (filled m6 (locals s 3) (hd (W 0) bases) (hd (W 0) counts)
    Earlier ltac:(lia) Slot7 Slot8) as [Base Count].
  refine (returned k _ _ _ (locals s 3) (hd (W 0) bases) (hd (W 0) counts) vs u All Earlier
    _ _ _ Path eq_refl Invoke).
  2: exact Base.
  2: exact Count.
  cbn [heap]. rewrite !AguaLPendingRuleNested.unchanged. exact Top.
Qed.

Local Opaque recursor.
Theorem dispatch_ok k s sig t :
  Rows -> adequate (locals s 1) (locals s 2) ->
  Tagged (heap s) (locals s 3) (locals s 1) (U (locals s 2)) ->
  At "rci_ci" (Datatypes.S k) dispatch s ->
  step P (exec P k) dispatch s = Ok (sig,t) ->
  Fits (heap t) (hd (W 0) (retVal sig)).
Proof.
  intros All Width Tag Site Body.
  destruct (X64Words.eqb (locals s 1) (W 5)) eqn:Five;
    [|exact (nonrec _ _ _ _ Width Tag Five Body)].
  pose proof (proj2 (proj2 (proj2 (proj2 Width))) Five) as Size.
  apply X64Words.eqb_spec in Five.
  destruct AguaLPendingRuleRecursor.tags as (_ & _ & A & B & C).
  unfold dispatch in Site,Body.
  destruct (bypass _ _ _ _ _ _ _ Site Body ltac:(rewrite Five;exact A)) as [S1 E1].
  destruct (bypass _ _ _ _ _ _ _ S1 E1 ltac:(rewrite Five;exact B)) as [S2 E2].
  destruct (bypass _ _ _ _ _ _ _ S2 E2 ltac:(rewrite Five;exact C)) as [S3 E3].
  assert (Test : evalC (Compare AguaL.Eq (Var 1) (Const (W 5))) s = Ok true).
  { cbn [evalC evalCmp evalE bind]. now rewrite Five,X64Words.eqb_refl. }
  pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ S3) Test)
    as Chosen.
  cbn [step] in E3. rewrite Test in E3. cbn [bind] in E3.
  destruct (bind_ok E3) as [[r u] [Run Last]].
  destruct (record_tail _ _ _ _ All Size Tag Chosen Run) as [NotNormal Fits0].
  destruct r;[contradiction| |];injection Last as Signal Done;subst sig t;exact Fits0.
Qed.

Lemma write_record k s sig t :
  Rows -> adequate (locals s 1) (locals s 2) ->
  At "rci_ci" (Datatypes.S k) AguaLPendingRomCi.writeRecord s ->
  step P (exec P k) AguaLPendingRomCi.writeRecord s = Ok (sig,t) ->
  Fits (heap t) (hd (W 0) (retVal sig)).
Proof.
  intros All Width Site Body. pose proof (reached _ _ _ _ _ _ Site) as Small.
  rewrite split_record in Site,Body.
  next_rom_call Site Body bases m1 Alloc.
  next_rom_store Site Body Bound.
  pose proof (new_tag _ _ _ _ _ (locals s 1) Small Alloc Bound) as K2.
  next_rom_call Site Body info m3 CvRun.
  pose proof (cv _ _ _ _ _ _ _ _ (proj1 Width) K2 CvRun) as K3.
  refine (dispatch_ok k _ sig t All _ _ Site Body).
  - exact Width.
  - exact K3.
Qed.

Local Opaque AguaLPendingRomCi.sizeChoice AguaLPendingRomCi.writeRecord.
Theorem headers : Rows -> AguaLPendingRuleBasisRom.Headers input pins.
Proof.
  intros All fuel m src dst n vs t Site _ _ Run.
  pose proof (@Descend _ _ _ _ _ _ _ _ _ _ [src] _ Site eq_refl AguaLPendingRomCi.ci_code)
    as Path.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRomCi.ci_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body heap AguaLPendingRomCi.constantInfo] in Path,Body.
  next_rom_call Path Body tags after Decode.
  destruct (assign _ _ _ _ _ _ _ _ (add src (W 8)) Path Body eq_refl) as [Choice Tail].
  cbn [step] in Tail.
  destruct (bind_ok Tail) as [[r u] [Select Last]].
  pose proof (reached _ _ _ _ _ _ Choice) as Small.
  destruct (AguaLPendingRomCi.select_size _ k _ _ _ (initial _ Small) Select)
    as (Normal0 & _ & Width).
  subst r. apply (f_equal heap) in Final. cbn [heap] in Final. subst vs t.
  exact (write_record k u sig last All Width (@Second _ _ _ _ _ _ _ _ _ _ Choice Select) Last).
Qed.
End Loaded.
End AguaLPendingRuleRomCi.
Print Assumptions ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.stable_tag
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.store_tag
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.old_room
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.old_tag
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.cv
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.caps
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.new_tag
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.split_record
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.other
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.nonrec
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.assign
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.call
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.put
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.bypass
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.returned
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.filled
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.record_tail
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.dispatch_ok
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.write_record
  ConLeche.AguaLPendingRuleRomCi.AguaLPendingRuleRomCi.headers.
