(** Every reached recursive promotion store is at or above the
    still-unpublished scratch frontier. The recursive promotion of
    one level cannot advance the active high cursor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLPendingPoolLists
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingTempListAfterReserve
  AguaCheckerSourceProgram AguaCheckerSourcePart040 AguaCheckerSourcePart042
  AguaLPendingSliceDirect AguaLPendingPinReadLevel AguaLPendingPinAllocate AguaLFrontPoolRoom
  AguaLArenaPoolAddress AguaLArenaSlots AguaLPendingSlicePoolTier
  AguaLPendingTempListAfterPiStore AguaLPendingBasisWidth
  AguaLPendingTempListAfterPiTier AguaLPendingTempListAfterPiHigh
  AguaLPendingTempListPiPromote.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLPendingPoolLists
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingTempListAfterReserve
  AguaLArenaPoolAddress AguaLArenaSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiPosition.
Local Notation P := AguaCheckerSourceProgram.
Module B := AguaLPendingTempListAfterPiStore.
Local Notation quiet := B.quiet.
Definition Ready m dst n :=
  Reserved dst n /\ poolTier (poolTop m) = W 1 /\
  U (poolIndex (poolTop m)) <= U (poolIndex dst).
Local Opaque AguaCheckerSourceProgram W U abiFuelM.
Lemma shift m dst n :
  X64Words.eqb n (W 0) = false -> Ready m dst n ->
  Ready m (add dst (W 1)) (sub n (W 1)).
Proof.
  intros Nonempty [[Tier Room] [High Lower]].
  destruct (AguaLPendingPoolLists.advance _ _ Nonempty Room) as [Same Fits].
  split;[exact (conj (eq_trans Same Tier) Fits)|].
  split;[exact High|].
  pose proof (AguaLPendingBasisWidth.pred _ Nonempty).
  pose proof (U_range (sub n (W 1))).
  assert (One : U (poolIndex dst) + U (W 1) < 1099511627776) by (rewrite one_unsigned;lia).
  rewrite (pool_slice_index _ _ One),add_unsigned,one_unsigned.
  rewrite Z.mod_small by (pose proof (pool_index_bound dst);unfold wordModulus;lia). lia.
Qed.
Lemma kept m t dst n :
  poolTop t = poolTop m -> Ready m dst n -> Ready t dst n.
Proof. intro Eq. unfold Ready. rewrite Eq. exact (fun H => H). Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation site := (Reach "check_a" abiFuelM [W 0] (loaded input pins)).
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      site owner (Datatypes.S k) a s ->
      Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call outputs f es => f = "promote_l_pool" -> forall vs, evalArgs es s = Ok vs ->
      site owner (Datatypes.S k) (Call outputs f es) s ->
      Ready (heap s) (localsInit vs 3) (localsInit vs 2)
  | St64T _ _ j _ => owner = "promote_l_pool" -> forall x, evalE j s = Ok x ->
      U (poolIndex (poolTop (heap s))) <= U x
  | _ => True
  end.
Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [B.quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A0 B]. split;[exact (IHa _ _ A0)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A0 B]. exact (conj (IHa _ _ A0) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq;subst f;discriminate Safe.
  - intro Eq;subst owner;discriminate Safe.
Qed.

Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac proceed t H := split;[apply plain;reflexivity|];intros t H _.
Local Ltac next t H :=
  let Eq := fresh "Eq" in reduce_body H; injection H as Eq; subst t.
Local Lemma pass owner k test tail s :
  (evalC test s = Ok false -> Scope owner k tail s) ->
  Scope owner k (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test; cbn [step evalE bind] in Run;
    [discriminate Run| |discriminate Run].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.

Lemma guarded k s :
  locals s 4 = poolTop (heap s) ->
  locals s 7 = poolTier (poolTop (heap s)) ->
  locals s 8 = poolIndex (poolTop (heap s)) ->
  Scope "pls_arm" k (Seq (Ite (Compare Ult (Len64T 0 (Var 7)) (Var 8)) (Stop (Const (W 0))) Skip)
    (Seq (Ite (Compare Ult (Binary BSub (Len64T 0 (Var 7)) (Var 8)) (Var 3))
        (Stop (Const (W 0))) Skip)
      (Seq (Call [5%nat] "promote_l_pool" [Var 0;Var 2;Var 3;Var 4])
        (Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 4) (Var 3)))
          (Seq (Call [6%nat] "pi_ls" [Var 4;Var 3]) (Return [Var 6])))))) s.
Proof.
  intros Top Tier Index. apply pass. intro First. apply pass. intro Second.
  cbn [evalC evalE evalCmp bind] in First,Second. injection First as Bound. injection Second as Space.
  rewrite Tier,Index in Bound,Space.
  pose proof (proj1 (AguaLPendingPinAllocate.size_guards (heap s) (locals s 3) Bound Space)) as Fits.
  split;[|intros;apply plain;reflexivity]. intros _ vs Eval Path.
  cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst vs.
  change (Ready (heap s) (locals s 4) (locals s 3)). rewrite Top.
  pose proof (AguaLPendingTempListAfterPiTier.capacity input pins _ _ _ _ Path eq_refl) as Cap.
  pose proof (AguaLPendingTempListAfterPiHigh.before _ _ _ _ _ _ Path) as High.
  exact (conj (conj High (AguaLFrontPoolRoom.pool_room_small _ _ _ (proj1 Cap) Fits))
    (conj High (Z.le_refl _))).
Qed.
Lemma lists k s :
  Scope "pls_arm" k (body AguaCheckerSourceFn1303) s.
Proof.
  cbn [body AguaCheckerSourceFn1303].
  do 2 (split;[apply plain;reflexivity|];intros ? _ _).
  proceed c Read. rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read).
  proceed d TierStep. next d TierStep. proceed e IndexStep. next e IndexStep.
  apply guarded;reflexivity.
Qed.
Lemma more k s tail :
  (X64Words.eqb (locals s 2) (W 0) = false -> Scope "promote_l_pool" k tail s) ->
  Scope "promote_l_pool" k
    (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step evalC evalCmp evalE bind] in Run.
  destruct (X64Words.eqb (locals s 2) (W 0)) eqn:Test;
    cbn [step evalArgs evalE bind] in Run;[discriminate Run|].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.

Lemma recursive k s :
  Ready (heap s) (locals s 3) (locals s 2) ->
  Scope "promote_l_pool" k (body AguaCheckerSourceFn1345) s.
Proof.
  intro Start. destruct (proj1 Start) as [Tier Room]. destruct (proj2 Start) as [High Lower]. cbn [body AguaCheckerSourceFn1345]. apply more. intro Nonempty.
  proceed a StepA. next a StepA. proceed b StepB. next b StepB.
  proceed c ReadCell. cbn [step] in ReadCell.
  destruct (bind_ok ReadCell) as [cell [_ Loaded]]. injection Loaded as LoadedEnd. subst c.
  proceed d Level. destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Level)
    as (args & values & u0 & Args & Call & DoneCall).
  assert (Cursor : poolTop (heap d) = poolTop (heap s)).
  { exact (AguaLPendingTempListPiPromote.sound (Datatypes.S k)
      (AguaL.Call [5%nat] "promote_l" [Var 0;Var 4]) _ Normal d eq_refl (eq_trans (exec_unroll P k _ _) Level) High). }
  subst d. pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as SameLocals.
  cbn [heap setLocs setLoc] in Cursor.
  split.
  - intros _ x Read. cbn [evalE bind setLocs setLoc locals Nat.eqb] in Read.
    rewrite SameLocals in Read.
    change (Ok (sub (locals s 3) (evalBin BShl (poolTier (locals s 3)) (W 40))) = Ok x) in Read.
    rewrite (AguaLPendingPoolLists.offset _ Tier) in Read. injection Read as Eq. subst x.
    cbn [heap setLocs setLoc]. rewrite Cursor. exact Lower.
  - intros mid Write _. cbn [step] in Write.
    destruct (bind_ok Write) as [u [_ Rest]]. destruct (bind_ok Rest) as [j [_ Next]].
    destruct (bind_ok Next) as [v [_ Done]].
    lazymatch type of Done with
    | (if ?b then _ else _) = _ => destruct b;[|discriminate Done]
    end.
    injection Done as End. subst mid.
    split;[|intros;apply plain;reflexivity].
    intros _ vs Eval _. cbn [evalArgs evalE bind setHeap setLocs setLoc locals Nat.eqb] in Eval.
    rewrite SameLocals in Eval. injection Eval as Eq. subst vs.
    change (Ready (set64 (heap u0) (tierA 0 u) j v)
      (add (locals s 3) (W 1)) (sub (locals s 2) (W 1))).
    refine (kept _ _ _ _ _ (shift _ _ _ Nonempty Start)).
    unfold poolTop at 1. rewrite read_word_set64_other by discriminate. exact Cursor.
Qed.
Definition At owner n c s :=
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - assert (Quiet : quiet "check_a" (body fd) = true).
    { pose proof (B.closed _ B.checked _ _ Lookup) as Good.
      apply orb_true_iff in Good as [Bad|Clear]; [discriminate Bad|exact Clear]. }
    destruct abiFuelM;[exact I|exact (plain _ _ _ _ Quiet)].
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (B.closed _ B.checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
    unfold B.special in Special. apply orb_true_iff in Special as [Lists|Copy].
    + apply String.eqb_eq in Lists. subst f. rewrite B.entry_code in Lookup.
      injection Lookup as Eq. subst fd. exact (lists _ _).
    + apply String.eqb_eq in Copy. subst f. rewrite B.copy_code in Lookup.
      injection Lookup as Eq. subst fd. apply recursive. exact (IH eq_refl values Args Path).
Qed.

Theorem position k a tier j e s x :
  site "promote_l_pool" (Datatypes.S k) (St64T a tier j e) s ->
  evalE j s = Ok x ->
  U (poolIndex (poolTop (heap s))) <= U x.
Proof. intros Path Read. exact (path _ _ _ _ Path eq_refl x Read). Qed.
End Actual.
End AguaLPendingTempListPiPosition.
