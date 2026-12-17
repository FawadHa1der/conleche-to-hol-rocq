(** Reduce the remaining env_push owner to the actual pointer vector
    returned by rom_basis_decls_a. The recursive installer checks the
    nonzero count before it loads the next pointer from IW. *)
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
  AguaCheckerSourcePart005 AguaCheckerSourcePart024.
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
Module AguaLPendingRuleBasis.
Local Notation P := AguaCheckerSourceProgram.

Definition selected owner f :=
  String.eqb f "install_basis_decl" ||
  (String.eqb f "install_basis_decls" ||
   (String.eqb f "env_push" && String.eqb owner "install_basis_decl")).
Fixpoint quiet owner c :=
  match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (selected owner f)
  | _ => true
  end.
Definition owners := ["check_basis_decl";"install_basis_decls";"install_basis_decl"].
Definition policy (p : program) := forallb
  (fun e => existsb (String.eqb (fst e)) owners || quiet (fst e) (body (snd e))) p.
Lemma closed : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : policy p = true ->
  forall owner fd, lookup p owner = Some fd ->
    In owner owners \/ quiet owner (body fd) = true.
Proof.
  induction p as [|[f code] rest IH];intros Check owner fd Find;[discriminate|].
  cbn [policy forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb owner f) eqn:E.
  - injection Find as Eq. subst fd. apply String.eqb_eq in E. subst owner.
    apply orb_true_iff in Head as [Inside|Plain];[left|right;exact Plain].
    apply existsb_exists in Inside as (g & Member & Same).
    apply String.eqb_eq in Same. subst g. exact Member.
  - exact (IH Tail _ _ Find).
Qed.

Local Opaque AguaCheckerSourceProgram W U add sub abiFuelM exec invoke run ld64 X64Words.eqb.

Local Notation iw := AguaLPendingBlockRecord.cell.
Local Notation block := AguaLPendingRuleBanks.block.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).

Definition Vector m src n := forall j, 0 <= j < U n -> Fits m (iw m (add src (W j))).
Definition Decoded := forall k s vs t,
  At "check_basis_decl" (Datatypes.S k)
    (Call [5%nat;6%nat] "rom_basis_decls_a" [Var 1]) s ->
  invoke P (exec P k) "rom_basis_decls_a" [locals s 1] s = Ok (vs,t) ->
  Vector (heap t) (hd (W 0) vs) (hd (W 0) (tl vs)).

Lemma advance k view p src n s vs t :
  PoolSmall (heap s) -> Vector (heap s) src n -> X64Words.eqb n (W 0) = false ->
  invoke P (exec P k) "install_basis_decl" [view;p] s = Ok (vs,t) ->
  Vector (heap t) (add src (W 1)) (sub n (W 1)).
Proof.
  intros Small Before More Run j Index.
  pose proof (AguaLPendingBasisWidth.pred _ More).
  pose proof (as_run _ _ _ _ _ _ Run) as Call.
  pose proof (block k "install_basis_decl" [view;p] _ _ _ eq_refl Small Call) as Keep0.
  rewrite add_assoc,add_word_constants.
  rewrite (AguaLPendingRuleSum.quiet k "install_basis_decl" _ _ _ _ eq_refl Call).
  exact (AguaLPendingRuleHeaders.later input pins _ _ _ Keep0 (Before (1+j) ltac:(lia))).
Qed.

Definition Entry owner s :=
  (owner = "install_basis_decl" -> Fits (heap s) (locals s 1)) /\
  (owner = "install_basis_decls" -> Vector (heap s) (locals s 1) (locals s 2)).
Fixpoint Scope owner (k:nat) c s {struct c} : Prop :=
  match c with
  | Seq a b => Scope owner k a s /\
      forall mid, step P (exec P k) a s = Ok (Normal,mid) ->
        At owner (Datatypes.S k) a s -> Scope owner k b mid
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => quiet owner a = true
  | Call _ f es => forall args, evalArgs es s = Ok args ->
      Entry f (State (heap s) (localsInit args)) /\
      (owner = "install_basis_decl" -> f = "env_push" ->
        Fits (heap s) (localsInit args 1))
  | _ => True
  end.

Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[apply IHa;exact A|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - intros actual Read. split.
    + split;intro Eq;subst f;discriminate Safe.
    + intros Eq Name. subst owner f. discriminate Safe.
Qed.

Lemma single k s :
  Entry "install_basis_decl" s ->
  Scope "install_basis_decl" k (body AguaCheckerSourceFn0797) s.
Proof.
  intros [Good _]. specialize (Good eq_refl).
  cbn [body AguaCheckerSourceFn0797].
  split;[apply plain;reflexivity|]. intros a Assigned Site.
  assert (A : Fits (heap a) (locals a 1)).
  { refine (AguaLPendingRulePublish.retain input pins _ _ 1%nat _ _ _
      _ Good Assigned Site). reflexivity. }
  split;[apply plain;reflexivity|]. intros b Find Path.
  assert (B : Fits (heap b) (locals b 1)).
  { refine (AguaLPendingRulePublish.retain input pins _ _ 1%nat _ _ _
      _ A Find Path). reflexivity. }
  split;[apply plain;reflexivity|]. intros c Guard Here.
  assert (C : Fits (heap c) (locals c 1)).
  { refine (AguaLPendingRulePublish.retain input pins _ _ 1%nat _ _ _
      _ B Guard Here). reflexivity. }
  split;[|intros;apply plain;reflexivity].
  intros args Read. split;[split;discriminate|].
  intros _ _. cbn [evalArgs evalE bind] in Read. injection Read as Eq. subst args. exact C.
Qed.

Lemma nonempty k s t :
  step P (exec P k)
    (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Var 0]) Skip) s = Ok (Normal,t) ->
  t = s /\ X64Words.eqb (locals s 2) (W 0) = false.
Proof.
  intro Run. cbn [step evalC evalCmp evalE evalArgs bind] in Run.
  destruct (X64Words.eqb (locals s 2) (W 0)) eqn:E;cbn [bind step] in Run;[discriminate|].
  injection Run as Eq. subst t. split;first [reflexivity|exact E].
Qed.

Lemma many k s :
  Entry "install_basis_decls" s ->
  Scope "install_basis_decls" k (body AguaCheckerSourceFn0798) s.
Proof.
  intros [_ Good]. specialize (Good eq_refl). cbn [body AguaCheckerSourceFn0798].
  split;[apply plain;reflexivity|]. intros a Guard _.
  destruct (nonempty _ _ _ Guard) as [Done More]. subst a.
  split;[apply plain;reflexivity|]. intros b Assigned _.
  cbn [step evalE bind] in Assigned.
  destruct (ld64 (heap s) (tier0 200) (locals s 1)) as [p|err] eqn:Read;
    cbn [bind] in Assigned;[|discriminate].
  injection Assigned as Eq. subst b.
  split.
  - intros args Eval. cbn [evalArgs evalE bind setLoc locals Nat.eqb] in Eval.
    injection Eval as Args. subst args. split;[split|];[|discriminate|discriminate].
    intros _. pose proof (AguaLPendingBasisWidth.pred _ More).
    pose proof (U_range (sub (locals s 2) (W 1))).
    pose proof (Good 0 ltac:(lia)) as Head.
    rewrite add_zero in Head. unfold iw in Head.
    rewrite (front_id_ld64 _ _ _ _ Read) in Head. exact Head.
  - intros c Prefix Site.
    destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Prefix)
      as (actual & vs & u & Args & Call & Last).
    cbn [evalArgs evalE bind setLoc locals Nat.eqb] in Args.
    injection Args as Actual. subst actual c.
    pose proof (advance k (locals s 0) p (locals s 1) (locals s 2)
      (setLoc s 3 p) vs u (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site)
      Good More Call) as Tail.
    split;[|intros;apply plain;reflexivity].
    intros args Eval. split;[split|];[discriminate| |discriminate].
    intros _. cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb] in Eval.
    rewrite (@invoke_locals _ _ _ _ _ _ _ Call) in Eval.
    cbn [setLoc locals Nat.eqb] in Eval. injection Eval as Params. subst args. exact Tail.
Qed.

Lemma check k s : Decoded -> Scope "check_basis_decl" k (body AguaCheckerSourceFn0179) s.
Proof.
  intro Tables. cbn [body AguaCheckerSourceFn0179].
  split;[apply plain;reflexivity|]. intros a _ _.
  split;[apply plain;reflexivity|]. intros b Prefix Site.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Prefix)
    as (actual & vs & u & Args & Call & Last).
  cbn [evalArgs evalE bind] in Args. injection Args as Actual. subst actual b.
  pose proof (Tables k a vs u Site Call) as Data.
  split;[|intros;apply plain;reflexivity].
  intros args Eval. split;[split|];[discriminate| |discriminate].
  intros _. cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb] in Eval.
  injection Eval as Params. subst args. exact Data.
Qed.

Lemma entry owner fd k s :
  Decoded -> lookup P owner = Some fd -> Entry owner s -> Scope owner k (body fd) s.
Proof.
  intros Tables Lookup Begin0. destruct (found _ closed _ _ Lookup) as [Inside|Quiet].
  2: { apply plain. exact Quiet. }
  cbn [owners In] in Inside. destruct Inside as [Eq|[Eq|[Eq|[]]]];subst owner.
  - rewrite AguaLPendingBasisWidth.check_code in Lookup. injection Lookup as Code. subst fd.
    exact (check k s Tables).
  - rewrite AguaLPendingBasisWidth.list_code in Lookup. injection Lookup as Code. subst fd.
    exact (many k s Begin0).
  - rewrite AguaLPendingBasisWidth.single_code in Lookup. injection Lookup as Code. subst fd.
    exact (single k s Begin0).
Qed.

Lemma reached owner fuel c s : Decoded -> At owner fuel c s ->
  match fuel with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intros Tables Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct abiFuelM;[exact I|]. apply (entry _ _ _ _ Tables Lookup).
    split;discriminate.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (plain _ _ _ _ IH).
  - destruct k;[exact I|exact IH].
  - pose proof (proj1 (IH values Args)) as Begin0.
    destruct k;[exact I|exact (entry _ _ _ _ Tables Lookup Begin0)].
Qed.

Theorem direct owner k outputs es s v p :
  Decoded ->
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok [v;p] ->
  Fits (heap s) p.
Proof.
  intros Tables Site Read.
  destruct (String.eqb owner "install_basis_decl") eqn:Which.
  - apply String.eqb_eq in Which.
    exact (proj2 (reached _ _ _ _ Tables Site [v;p] Read) Which eq_refl).
  - apply String.eqb_neq in Which.
    exact (AguaLPendingRulePublish.direct input pins _ _ _ _ _ _ _ Site Read Which).
Qed.
Theorem preserve owner k outputs es s args vs t :
  Decoded ->
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok args ->
  invoke P (exec P k) "env_push" args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Tables Site Read Run.
  destruct (AguaLPendingRulePublish.pair input pins _ _ _ _ _ _ Site Read) as (v & p & Reply).
  subst args. exact (AguaLPendingRuleHeaders.push input pins k v p s vs t
    (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site)
    (direct _ _ _ _ _ _ _ Tables Site Read) Run).
Qed.
End Loaded.
End AguaLPendingRuleBasis.
Print Assumptions ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.closed
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.found
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.advance
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.plain
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.single
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.nonempty
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.many
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.check
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.entry
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.reached
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.direct
  ConLeche.AguaLPendingRuleBasis.AguaLPendingRuleBasis.preserve.
