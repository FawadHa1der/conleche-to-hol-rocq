(** Both branches of tgt_stored_rules. Reconstruct the actual path
    to the level copy and keep its leaf through the expression copy.
    The returned pointer vector supplies the inputs for cons_block_recs_push. *)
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
  AguaLPendingBlockRecord AguaLPendingRuleNested AguaLPendingRuleSum
  AguaLInlineBody AguaLPendingRuleStartStored AguaLPendingPinReadLevel AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingBlockPush AguaCheckerSourcePart010 AguaCheckerSourcePart051.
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
Module AguaLPendingRuleStored.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U add abiFuelM exec invoke run ld64 X64Words.eqb.
Local Notation block := AguaLPendingRuleBanks.block.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Sources := (AguaLPendingRuleCopies.Sources input pins).
Local Notation Vector := (AguaLPendingRuleCopies.Vector input pins).
Definition Output m vs :=
  Sources m (span m) (hd (W 0) vs) (hd (W 0) (tl vs)).
Lemma take owner k outputs name es next s r t :
  At owner (Datatypes.S k) (Seq (Call outputs name es) next) s ->
  step P (exec P k) (Seq (Call outputs name es) next) s = Ok (r,t) ->
  exists args replies u,
    At owner (Datatypes.S k) (Call outputs name es) s /\
    evalArgs es s = Ok args /\
    invoke P (exec P k) name args s = Ok (replies,u) /\
    At owner (Datatypes.S k) next (setLocs u outputs replies) /\
    step P (exec P k) next (setLocs u outputs replies) = Ok (r,t).
Proof.
  intros Site Body.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Body) as (mid & One & Tail).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ One) as (args & vs & u & Read & Run & Last).
  subst mid. exists args,vs,u.
  exact (conj (@First _ _ _ _ _ _ _ _ _ Site)
    (conj Read (conj Run (conj (@Second _ _ _ _ _ _ _ _ _ _ Site One) Tail)))).
Qed.
Lemma choose k test es next s r t :
  At "tgt_stored_rules" (Datatypes.S k) (Seq (Ite test (Return es) Skip) next) s ->
  step P (exec P k) (Seq (Ite test (Return es) Skip) next) s = Ok (r,t) ->
  (t = s /\ evalArgs es s = Ok (retVal r)) \/
  (At "tgt_stored_rules" (Datatypes.S k) next s /\
   step P (exec P k) next s = Ok (r,t)).
Proof.
  intros Site Body. cbn [step] in Body.
  destruct (evalC test s) as [[|]|err] eqn:Guard;cbn [bind step] in Body;[| |discriminate].
  - destruct (evalArgs es s) as [vs|err] eqn:Read;cbn [bind] in Body;[|discriminate].
    injection Body as Signal Done. subst r t. left. split;[reflexivity|first [exact Read|reflexivity]].
  - right. split;[|exact Body]. refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
    cbn [step]. rewrite Guard. reflexivity.
Qed.
Lemma levels k es s src n vs t :
  At "tgt_stored_rules" (Datatypes.S k) (Call [13%nat;14%nat] "er_from_iw" es) s ->
  evalArgs es s = Ok [src;n] ->
  invoke P (exec P k) "er_from_iw" [src;n] s = Ok (vs,t) ->
  exists d, vs = [d;n] /\ Vector (heap t) (span (heap t)) d n.
Proof.
  intros Site Read Run.
  destruct (AguaLPendingRuleNested.from_iw k src n (heap s) vs (heap t)
    (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site)
    (as_run _ _ _ _ _ _ Run)) as (d & Reply & Room).
  subst vs. exists d. split;[reflexivity|]. split;[lia|].
  exact (AguaLPendingRuleRecursor.FromNested input pins k es s src d n t (heap t)
    Site Read Run (fun _ _ => eq_refl)).
Qed.

Lemma originals k s args values t :
  PoolSmall (heap s) ->
  List.length args = 7%nat ->
  invoke P (exec P k) "sum_rules" args s = Ok (values,t) ->
  Output (heap t) values.
Proof.
  intros Small Size Run.
  destruct args as [|a [|b [|c [|d [|e [|f [|g [|h rest]]]]]]]];try discriminate Size.
  exact (AguaLPendingRuleSum.sum input pins k a b c d e f g (heap s) values (heap t)
    Small (as_run _ _ _ _ _ _ Run)).
Qed.

(** The arguments of sum_rules contain loads. Its result holds
    independently of those values. The remap branch gets the level pair
    from positions 13 and 14 through the second er_from_iw call. *)
Theorem stored fuel args m values t :
  At "tgt_stored_rules" fuel (body AguaCheckerSourceFn1647) (State m (localsInit args)) ->
  run P fuel "tgt_stored_rules" args m = Ok (values,t) ->
  Output t values.
Proof.
  intros Site Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleStartStored.code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1647 heap] in Body,Site.
  subst values. apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  destruct (take _ _ _ _ _ _ _ _ _ Site Body)
    as (sumArgs & initial & mid & SumSite & SumArgs & Sum & TestSite & Test).
  destruct (choose _ _ _ _ _ _ _ TestSite Test) as [[Done Return0]|[MoreSite More]].
  - subst last. cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl] in Return0.
    injection Return0 as Out. first [rewrite <- Out | rewrite Out].
    cbn [heap setLocs setLoc]. unfold Output. cbn [hd tl].
    exact (originals k _ _ _ _ (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ SumSite)
      (@AguaLInlineBody.eval_args_length _ _ _ SumArgs) Sum).
  - destruct (take _ _ _ _ _ _ _ _ _ MoreSite More)
      as (auxArgs & aux & auxState & _ & _ & _ & LevelSite & LevelBody).
    destruct (take _ _ _ _ _ _ _ _ _ LevelSite LevelBody)
      as (levelArgs & lvls & afterLevels & LevelPath & ReadLevels & CopyLevels & ExprSite & ExprBody).
    change (Ok [hd (W 0) (tl aux);hd (W 0) (tl (tl aux))] = Ok levelArgs) in ReadLevels.
    injection ReadLevels as Actual. subst levelArgs.
    destruct (levels k _ _ (hd (W 0) (tl aux)) (hd (W 0) (tl (tl aux)))
      lvls afterLevels LevelPath eq_refl CopyLevels)
      as (d & Reply & Vector0).
    subst lvls.
    destruct (take _ _ _ _ _ _ _ _ _ ExprSite ExprBody)
      as (exprArgs & exprs & afterExprs & ExprPath & ReadExprs & CopyExprs & MapSite & MapBody).
    cbn [evalArgs evalE bind] in ReadExprs. injection ReadExprs as ActualE. subst exprArgs.
    pose proof (block k "er_from_iw" [_;_] _ _ _ eq_refl
      (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ ExprPath)
      (as_run _ _ _ _ _ _ CopyExprs)) as Keep0.
    pose proof (AguaLPendingRuleNested.reuse input pins _ _ _ _ Keep0 Vector0) as Current.
    destruct (take _ _ _ _ _ _ _ _ _ MapSite MapBody)
      as (mapArgs & results & final & Path & ReadMap & Map & _ & Answer).
    cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl] in ReadMap.
    rewrite (@invoke_locals _ _ _ _ _ _ _ CopyExprs) in ReadMap.
    cbn [setLocs setLoc locals Nat.eqb hd tl] in ReadMap.
    injection ReadMap as ActualM. subst mapArgs.
    cbn [step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl] in Answer.
    injection Answer as Signal Done. subst sig last.
    cbn [heap setLocs setLoc retVal]. unfold Output. cbn [hd tl].
    apply AguaLPendingRuleNested.sources.
    exact (AguaLPendingRuleNested.remap input pins k _ _ d (hd (W 0) (tl (tl aux)))
      (hd (W 0) exprs) (hd (W 0) (tl exprs)) (heap afterExprs) results (heap final)
      (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Path)
      Current (as_run _ _ _ _ _ _ Map)).
Qed.

(** Recover the unique producer at any reached call to the publisher.
    Outside cons_block_recs_tf the generated bodies contain no such
    call. Within it, slots 13 and 14 are exactly the returned pair. *)
Fixpoint quiet c :=
  match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "cons_block_recs_push")
  | _ => true
  end.
Definition policy (p : program) :=
  forallb (fun e => String.eqb (fst e) "cons_block_recs_tf" || quiet (body (snd e))) p.
Lemma exclusive : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : policy p = true ->
  forall owner fd, lookup p owner = Some fd ->
    owner = "cons_block_recs_tf" \/ quiet (body fd) = true.
Proof.
  induction p as [|[f code] rest IH];intros Check owner fd Find;[discriminate|].
  cbn [policy forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb owner f) eqn:Eqn.
  - injection Find as Eq. subst fd. apply String.eqb_eq in Eqn. subst owner.
    apply orb_true_iff in Head as [Yes|No];[left;apply String.eqb_eq;exact Yes|right;exact No].
  - exact (IH Tail _ _ Find).
Qed.
Fixpoint Scope owner (k : nat) c s {struct c} : Prop :=
  match c with
  | Seq a b => Scope owner k a s /\
      forall mid, step P (exec P k) a s = Ok (Normal,mid) ->
        At owner (Datatypes.S k) a s -> Scope owner k b mid
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => quiet a = true
  | Call _ name args => name = "cons_block_recs_push" ->
      forall v cv a b src n, evalArgs args s = Ok [v;cv;a;b;src;n] ->
        Sources (heap s) (span (heap s)) src n
  | _ => True
  end.
Lemma plain owner k c s : quiet c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[apply IHa;exact A|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - intro Eq. subst f. discriminate Safe.
Qed.
Lemma ready k s : Scope "cons_block_recs_tf" k (body AguaCheckerSourceFn0348) s.
Proof.
  cbn [body AguaCheckerSourceFn0348].
  do 8 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[apply plain;reflexivity|]. intros next Run Site.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & vs & u & Args & Call & Last).
  pose proof (stored k args _ vs (heap u)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Site Args AguaLPendingRuleStartStored.code)
    (as_run _ _ _ _ _ _ Call)) as Rows.
  subst next. split;[|intros;apply plain;reflexivity].
  intros _ v cv a b src n Read.
  change (Ok [locals u 5;locals u 7;locals u 11;locals u 12;
    hd (W 0) vs;hd (W 0) (tl vs)] = Ok [v;cv;a;b;src;n]) in Read.
  injection Read as V C A B Off Len. subst src n. exact Rows.
Qed.
Lemma entry owner fd k s :
  lookup P owner = Some fd -> Scope owner k (body fd) s.
Proof.
  intro Lookup. destruct (found _ exclusive _ _ Lookup) as [Here|Quiet].
  - subst owner. rewrite AguaLPendingBlockPush.cons_block_recs_tf_code in Lookup.
    injection Lookup as Eq. subst fd. apply ready.
  - apply plain. exact Quiet.
Qed.
Lemma reached owner fuel c s : At owner fuel c s ->
  match fuel with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct abiFuelM;[exact I|exact (entry _ _ _ _ Lookup)].
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (plain _ _ _ _ IH).
  - destruct k;[exact I|exact IH].
  - destruct k;[exact I|exact (entry _ _ _ _ Lookup)].
Qed.

Theorem push owner k outputs args s v cv a b src n vs t :
  At owner (Datatypes.S k) (Call outputs "cons_block_recs_push" args) s ->
  evalArgs args s = Ok [v;cv;a;b;src;n] ->
  invoke P (exec P k) "cons_block_recs_push" [v;cv;a;b;src;n] s = Ok (vs,t) ->
  AguaLPendingRuleBanks.Pushed input pins (heap s) (heap t) /\
  (AguaLPendingRuleBanks.Live (heap s) ->
   AguaLPendingRuleRecursor.Published input pins (heap s) ->
   AguaLPendingRuleBanks.Live (heap t) /\
   AguaLPendingRuleRecursor.Published input pins (heap t)).
Proof.
  intros Site Args Run.
  exact (AguaLPendingRuleBanks.reached input pins owner k outputs args s v cv a b src n vs t
    Site Args Run (reached _ _ _ _ Site eq_refl v cv a b src n Args)).
Qed.
End Loaded.
End AguaLPendingRuleStored.
Print Assumptions ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.take
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.choose
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.levels
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.originals
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.stored
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.exclusive
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.found
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.plain
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.ready
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.entry
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.reached
  ConLeche.AguaLPendingRuleStored.AguaLPendingRuleStored.push.
