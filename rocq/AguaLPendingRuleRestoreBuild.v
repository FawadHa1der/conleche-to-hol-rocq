(** Follow the generated temporary-recursion publisher. The saved
    stamp and pointer are read before pushing the temporary record.
    Preserve both through the recursive suffix and the IW list copy. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingNameFields
  AguaLPendingNameFrame AguaLPendingRuleCopies AguaLPendingBlockPush AguaLPendingBlockKeep
  AguaLPendingBlockCheck AguaLPendingEnvPush AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleBanks AguaLPendingRuleHeaders AguaLPendingRulePointers
  AguaLPendingRuleRestore AguaLPendingRuleErase AguaLPendingBasisWidth AguaLPendingBlockRecord
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingBlockTemps AguaLProtectedArray
  AguaCheckerSourcePart007 AguaCheckerSourcePart008 AguaCheckerSourcePart014
  AguaCheckerSourcePart019 AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingIwPrefix AguaLPendingBlockTemps AguaLProtectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRestoreBuild.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation iw := AguaLPendingBlockRecord.cell.
Local Notation top := AguaLPendingBlockRecord.top.
Local Notation block := AguaLPendingRuleBanks.block.
Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Definition plain f := existsb (String.eqb f)
  ["env_row_get";"env_ix";"class_fe_r_rec";"erec_alloc";"rec3";"iw_alloc";"sl_cons";"iw_copy"].
Definition check (p : program) := forallb (fun a => arrayProgramSafeb a plain p)
  AguaLPendingNameFrame.banks.
Lemma checked : check P = true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent ld64.
Lemma same k f args m vs t :
  plain f = true -> run P k f args m = Ok (vs,t) ->
  forall q, Row t q -> Row m q.
Proof.
  intros Safe Call q (a & h & stamp & Bank & Read & Present & Ptr).
  pose proof checked as Check. unfold check in Check. rewrite forallb_forall in Check.
  pose proof (call_array_preserved a plain P k f args _ _ _
    (array_program_closed _ _ _ (Check a Bank)) Safe
    (from_run _ _ _ _ _ _ Call) (tier0 a) eq_refl) as Same.
  cbn [heap] in Same.
  exists a,h,stamp. unfold ld64 in Read,Ptr. rewrite Same in Read,Ptr.
  exact (conj Bank (conj Read (conj Present Ptr))).
Qed.

Local Opaque ld64.
Lemma rec3_code : lookup P "rec3" = Some AguaCheckerSourceFn1389.
Proof. reflexivity. Qed.
Lemma record_three fuel h stamp p m vs t :
  run P fuel "rec3" [h;stamp;p] m = Ok (vs,t) ->
  let r := hd (W 0) vs in
  Grows m t /\ U r + 3 <= top t /\
  iw t (add r (W 1)) = stamp /\ iw t (add r (W 2)) = p.
Proof.
  intro Run.
  destruct (AguaLPendingIwWrites.record_frame "rec3" 3 fuel [h;stamp;p] m vs t
    AguaLPendingIwWrites.record3 ltac:(lia) ltac:(unfold wordModulus;lia) Run)
    as (Growth & Base & Size & Limit).
  cbv zeta. split;[exact Growth|].
  change (top t = top m + 3) in Size. split;[lia|].
  destruct (@invoke_body _ _ _ _ _ _ _ _ rec3_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & StateEq).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1389 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "iw_alloc" [W 3] m) as [[ptr next]|err] eqn:Alloc;
    reduce_body Body;[|discriminate].
  do 3 match type of Body with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?;reduce_body Body;[|discriminate]
  end.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
  assert (Room : U (hd (W 0) vs) + 3 < wordModulus) by lia.
  rewrite Result in Room |- *. cbn [retVal hd] in Room |- *.
  rewrite StateEq. unfold iw. split.
  - rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.separate;lia).
    apply read_word_here. assumption.
  - apply read_word_here. assumption.
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Good := (AguaLPendingRuleRestore.Good input pins).
Local Notation Entry := (AguaLPendingRuleRestore.Entry input pins).
Local Notation Undo := (AguaLPendingRuleRestore.Undo input pins).
Local Notation Saved := (AguaLPendingRuleRestore.Saved input pins).
Local Notation saved_later := (AguaLPendingRuleRestore.saved_later input pins).
Local Notation entry_later := (AguaLPendingRuleRestore.entry_later input pins).

Lemma plain_call k f args m vs t :
  Good m -> plain f = true ->
  AguaLPendingBlockCheck.supported f (List.length args) = true ->
  run P k f args m = Ok (vs,t) ->
  Good t /\ Keep (pool m) t.
Proof.
  intros [Size [Live Pub]] Safe Supported Call.
  pose proof (block k f args m vs t Supported Size Call) as Kept.
  split;[|exact Kept]. split;[exact (proj1 Kept)|].
  exact (AguaLPendingRuleBanks.transport input pins m t Kept
    (same k f args m vs t Safe Call) Live Pub).
Qed.

Lemma save k h m row a args info b v pushed c recs u :
  Good m ->
  run P k "env_row_get" [h] m = Ok (row,a) ->
  run P k "class_fe_r_rec" args a = Ok (info,b) ->
  run P k "env_push" [v;hd (W 0) info] b = Ok (pushed,c) ->
  run P k "rec3" [h;hd (W 0) row;hd (W 0) (tl row)] c = Ok (recs,u) ->
  Good u /\ Grows m u /\ Entry u (hd (W 0) recs).
Proof.
  intros Ready Read Alloc Push Log.
  pose proof (AguaLPendingRuleRestore.get input pins k h m row a Ready Read) as Was.
  destruct (plain_call k "env_row_get" [h] m row a Ready eq_refl eq_refl Read) as [A KA].
  destruct (plain_call k "class_fe_r_rec" args a info b A eq_refl eq_refl Alloc) as [B KB].
  pose proof (block k "env_push" [v;hd (W 0) info] b pushed c eq_refl (proj1 B) Push) as KC.
  assert (C : Good c).
  { split;[exact (proj1 KC)|].
    pose proof (AguaLPendingRuleHeaders.temporary_fits input pins k args
      (State a (localsInit [])) info (State b (localsInit [])) (proj1 A)
      (from_run _ _ _ _ _ _ Alloc)) as New.
    exact (AguaLPendingRuleHeaders.push input pins k v (hd (W 0) info)
      (State b (localsInit [])) pushed (State c (localsInit [])) (proj1 B) New
      (from_run _ _ _ _ _ _ Push) (proj1 (proj2 B)) (proj2 (proj2 B))). }
  destruct (plain_call k "rec3" [h;hd (W 0) row;hd (W 0) (tl row)] c recs u C
    eq_refl eq_refl Log) as [Result KU].
  destruct (record_three _ _ _ _ _ _ _ Log) as (G & Range & Stamp & Ptr).
  split;[exact Result|]. split.
  - exact (chain m a u (quiet_run "env_row_get" k [h] m row a eq_refl Read)
      (chain a b u (quiet_run "class_fe_r_rec" k args a info b eq_refl Alloc)
        (chain b c u (quiet_run "env_push" k [v;hd (W 0) info] b pushed c eq_refl Push) G))).
  - split;[exact Range|]. rewrite Stamp,Ptr.
    exact (saved_later _ _ _ _ KU (saved_later _ _ _ _ KC
      (saved_later _ _ _ _ KB (saved_later _ _ _ _ KA Was)))).
Qed.

Lemma prepend k r ptr n m vs t :
  Good m -> Entry m r -> Undo m ptr n ->
  run P k "sl_cons" [r;ptr;n] m = Ok (vs,t) ->
  Good t /\ Grows m t /\ Undo t (hd (W 0) vs) (hd (W 0) (tl vs)).
Proof.
  intros Ready Head Tail Call.
  destruct (plain_call k "sl_cons" [r;ptr;n] m vs t Ready eq_refl eq_refl Call)
    as [Result Kept].
  pose proof (AguaLPendingIwWrites.cons _ _ _ _ _ _ _ Call) as Growth.
  pose proof (AguaLPendingRulePointers.cons (Entry m) k r ptr n m vs t Call Head Tail) as Out.
  split;[exact Result|]. split;[exact Growth|]. intros j Index.
  destruct (Out _ Index) as [Bound Item].
  exact (conj Bound (entry_later _ _ _ Kept Growth Item)).
Qed.

Local Tactic Notation "read_one" ident(Body) ident(x) :=
  match type of Body with
  | context [ld64 ?m ?a ?i] =>
      destruct (ld64 m a i) as [x|err];reduce_body Body;[|discriminate Body]
  end.
Local Tactic Notation "next_call" ident(Body) ident(out) ident(m') ident(Inv) :=
  rewrite invoke_from_run in Body;cbn [heap setLoc setHeap] in Body;
  match type of Body with
  | context [run ?pgm ?fuel ?f ?args ?mem0] =>
      destruct (run pgm fuel f args mem0) as [[out m']|err] eqn:Inv;
        reduce_body Body;[|discriminate Body]
  end.

Lemma empty m :
  Good m -> Good m /\ Grows m m /\ Undo m (W 0) (W 0).
Proof.
  intro Ready. split;[exact Ready|]. split;[apply AguaLPendingIwPrefix.refl|].
  intros j Index. assert (Zero : U (W 0) = 0) by (rewrite U_W;reflexivity). rewrite Zero in Index. lia.
Qed.

Theorem build_go fuel cvs n major recs nr v i m values t :
  Good m ->
  run P fuel "class_fe_r_go" [cvs;n;major;recs;nr;v;i] m = Ok (values,t) ->
  Good t /\ Grows m t /\ Undo t (hd (W 0) (tl values)) (hd (W 0) (tl (tl values))).
Proof.
  revert cvs n major recs nr v i m values t.
  induction fuel as [|k IH]; intros cvs n major recs nr v i m values t Ready Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ class_fe_r_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & Final);[rewrite exec_zero in Body;discriminate|].
  apply (f_equal heap) in Final.
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0256 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0));reduce_body Body.
  { injection Body as Signal Done. subst sig last. cbn [heap] in Final.
    rewrite Result,Final. exact (empty m Ready). }
  destruct (X64Words.eqb major (W 0));reduce_body Body.
  { injection Body as Signal Done. subst sig last. cbn [heap] in Final.
    rewrite Result,Final. exact (empty m Ready). }
  read_one Body ptr. read_one Body h.
  next_call Body row a Read.
  destruct (U i <? U nr);reduce_body Body.
  1: read_one Body recptr;read_one Body second;read_one Body first.
  all: next_call Body info b Alloc.
  all: next_call Body pushed c Push.
  all: next_call Body logged u Log.
  all: next_call Body rest middle Tail.
  all: next_call Body undos after Cons.
  all: injection Body as Signal Done;subst sig last;
    cbn [heap setLoc setLocs] in Final;rewrite Result,Final;cbn [retVal hd tl].
  all: destruct (save k h m row a _ info b v pushed c logged u Ready Read Alloc Push Log)
    as (Pre & Grow & Item).
  all: destruct (IH (add cvs (W 1)) (sub n (W 1)) (sub major (W 1)) recs nr
    (hd (W 0) pushed) (add i (W 1)) u rest middle Pre Tail)
    as (Mid & Step & Items).
  all: pose proof (block k "class_fe_r_go"
    [add cvs (W 1);sub n (W 1);sub major (W 1);recs;nr;hd (W 0) pushed;add i (W 1)]
    u rest middle eq_refl (proj1 Pre) Tail) as Kept.
  all: destruct (prepend k (hd (W 0) logged) (hd (W 0) (tl rest))
    (hd (W 0) (tl (tl rest))) middle undos after Mid
    (entry_later u middle _ Kept Step Item) Items Cons) as (DoneState & More & Records).
  all: exact (conj DoneState (conj (chain m u after Grow (chain u middle after Step More)) Records)).
Qed.

Theorem build fuel shape cvs n classes major v m values t :
  Good m ->
  run P fuel "class_fe_r" [shape;cvs;n;classes;major;v] m = Ok (values,t) ->
  Good t /\ Grows m t /\ Undo t (hd (W 0) (tl values)) (hd (W 0) (tl (tl values))).
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_fe_r_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0255 body] in Body. reduce_body Body.
  read_one Body recs. read_one Body nr.
  next_call Body out next Go.
  injection Body as Signal Done. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setLocs] in Final.
  rewrite Result,Final. exact (build_go _ _ _ _ _ _ _ _ _ _ _ Ready Go).
Qed.

(** Intervening phases may append EREC and IW data. No assumption
    about the final pop's bank contents is needed. *)
Theorem paired k shape cvs n classes major v m vs a b j values t :
  Good m ->
  run P k "class_fe_r" [shape;cvs;n;classes;major;v] m = Ok (vs,a) ->
  Keep (pool a) b -> Grows a b ->
  (forall p, Row b p -> Row a p) ->
  run P j "gen_rec_check_pop_all"
    [hd (W 0) vs;hd (W 0) (tl vs);hd (W 0) (tl (tl vs))] b = Ok (values,t) ->
  Good t /\ U (hd (W 0) values) = U v.
Proof.
  intros Ready Push Prior Growth Earlier Pop.
  destruct (build _ _ _ _ _ _ _ _ _ _ Ready Push) as ([_ [Live Pub]] & _ & Data).
  assert (Before : Good b).
  { split;[exact (proj1 Prior)|].
    exact (AguaLPendingRuleBanks.transport input pins a b Prior Earlier Live Pub). }
  split.
  - exact (AguaLPendingRuleRestore.restore_good input pins _ _ _ _ _ _ _ Before
      (AguaLPendingRuleRestore.undo_later input pins _ _ _ _ Prior Growth Data) Pop).
  - pose proof (AguaLPendingBlockTemps.temporary _ _ _ _ _ _ _ _ _ _ Push) as Count.
    pose proof (U_range v).
    rewrite (AguaLPendingBlockTemps.restore _ _ _ _ _ _ _ Pop ltac:(lia)). lia.
Qed.
End Loaded.
End AguaLPendingRuleRestoreBuild.
Print Assumptions ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.checked
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.same
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.rec3_code
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.record_three
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.plain_call
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.save
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.prepend
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.empty
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.build_go
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.build
  ConLeche.AguaLPendingRuleRestoreBuild.AguaLPendingRuleRestoreBuild.paired.
