(** Even before any successful outer return, the actual
    promote_l_pool writer always targets the scratch tier. The guard
    on the initial slice precedes the first recursive call. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLPendingPoolLists
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingTempListAfterReserve
  AguaCheckerSourceProgram AguaCheckerSourcePart040 AguaCheckerSourcePart042
  AguaLPendingSliceDirect AguaLPendingPinReadLevel AguaLPendingPinAllocate AguaLFrontPoolRoom
  AguaLPendingTempListAfterPiTier AguaLPendingTempListAfterPiHigh.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLPendingPoolLists
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingTempListAfterReserve.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiStore.
Local Notation P := AguaCheckerSourceProgram.
Lemma entry_code : lookup P "pls_arm" = Some AguaCheckerSourceFn1303.
Proof. reflexivity. Qed.
Lemma copy_code : lookup P "promote_l_pool" = Some AguaCheckerSourceFn1345.
Proof. reflexivity. Qed.
Definition special owner :=
  String.eqb owner "pls_arm" || String.eqb owner "promote_l_pool".
Fixpoint quiet owner c := match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (String.eqb f "promote_l_pool")
  | St64T _ _ _ _ => negb (String.eqb owner "promote_l_pool")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (fst e) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet f (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U abiFuelM.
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
      Reserved (localsInit vs 3) (localsInit vs 2)
  | St64T _ e _ _ => owner = "promote_l_pool" -> forall v, evalE e s = Ok v -> v = W 1
  | _ => True
  end.
Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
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
  change (Reserved (locals s 4) (locals s 3)). rewrite Top.
  pose proof (AguaLPendingTempListAfterPiTier.capacity input pins _ _ _ _ Path eq_refl) as Cap.
  split.
  - exact (AguaLPendingTempListAfterPiHigh.before _ _ _ _ _ _ Path).
  - exact (AguaLFrontPoolRoom.pool_room_small _ _ _ (proj1 Cap) Fits).
Qed.
Lemma lists k s :
  Scope "pls_arm" k (body AguaCheckerSourceFn1303) s.
Proof.
  cbn [body AguaCheckerSourceFn1303].
  do 2 (split;[apply plain;reflexivity|];intros ? _ _).
  proceed c Read. rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read).
  proceed d Tier. next d Tier. proceed e Index. next e Index.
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
  Reserved (locals s 3) (locals s 2) ->
  Scope "promote_l_pool" k (body AguaCheckerSourceFn1345) s.
Proof.
  intros [Tier Room]. cbn [body AguaCheckerSourceFn1345]. apply more. intro Nonempty.
  proceed a StepA. next a StepA. proceed b StepB. next b StepB.
  proceed c ReadCell. cbn [step] in ReadCell.
  destruct (bind_ok ReadCell) as [cell [_ Loaded]]. injection Loaded as LoadedEnd. subst c.
  proceed d Level. destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Level)
    as (args & values & u0 & Args & Call & DoneCall).
  subst d. pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as SameLocals.
  split.
  - intros _ v Read. cbn [evalE setLocs setLoc locals Nat.eqb] in Read.
    rewrite SameLocals in Read. change (Ok (poolTier (locals s 3)) = Ok v) in Read.
    injection Read as Eq. subst v. exact Tier.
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
    destruct (advance _ _ Nonempty Room) as [Same Fits].
    exact (conj (eq_trans Same Tier) Fits).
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
    { pose proof (closed _ checked _ _ Lookup) as Good.
      apply orb_true_iff in Good as [Bad|Clear]; [discriminate Bad|exact Clear]. }
    destruct abiFuelM;[exact I|exact (plain _ _ _ _ Quiet)].
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
    unfold special in Special. apply orb_true_iff in Special as [Lists|Copy].
    + apply String.eqb_eq in Lists. subst f. rewrite entry_code in Lookup.
      injection Lookup as Eq. subst fd. exact (lists _ _).
    + apply String.eqb_eq in Copy. subst f. rewrite copy_code in Lookup.
      injection Lookup as Eq. subst fd. apply recursive. exact (IH eq_refl values Args Path).
Qed.

Theorem tier k a e j value s u :
  site "promote_l_pool" (Datatypes.S k) (St64T a e j value) s ->
  evalE e s = Ok u -> u = W 1.
Proof. intros Path Read. exact (path _ _ _ _ Path eq_refl u Read). Qed.
End Actual.
End AguaLPendingTempListAfterPiStore.
Print Assumptions AguaLPendingTempListAfterPiStore.checked
  AguaLPendingTempListAfterPiStore.lists
  AguaLPendingTempListAfterPiStore.tier.
