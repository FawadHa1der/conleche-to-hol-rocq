(** The only entrance to pi_ls follows the completed promotion and
    the actual publication in pls_arm. Keep the parent call site and
    its execution fuel, arguments and heap for the individual returns. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingPinReadLevel
  AguaLPendingSliceCopies AguaLPendingSlicePromote AguaLPendingSliceArmSite
  AguaLPendingSliceBounds AguaLPendingSliceBypass
  AguaLPendingTempListAfterPiTier AguaLPendingTempListAfterPiHigh
  AguaCheckerSourceProgram AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceCopies AguaLPendingSliceBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiArm.
Local Notation P := AguaCheckerSourceProgram.
Definition special owner := String.eqb owner "pls_arm".
Fixpoint quiet (owner:string) c := match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (String.eqb f "pi_ls")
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
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke run set64 bound add.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation promote := AguaLPendingSlicePromote.promote.
Definition Origin k start vs out n base :=
  At "pls_arm" (Datatypes.S k) promote start /\
  locals start 4 = base /\ locals start 3 = n /\
  run P k "promote_l_pool" [locals start 0;locals start 2;n;base] (heap start) = Ok (vs,out) /\
  poolTier base = W 1 /\ U (poolIndex base) + U n < 1099511627776.
Definition Published k s :=
  exists start vs out, Origin k start vs out (locals s 1) (locals s 0) /\
    heap s = set64 out (tier0 1) (W 0) (add (locals s 0) (locals s 1)).
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => quiet owner a = true
  | Call _ f es => f = "pi_ls" -> forall vs, evalArgs es s = Ok vs ->
      Published k (State (heap s) (localsInit vs))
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
  - exact Safe.
  - intro Eq;subst f;discriminate Safe.
Qed.

Lemma completion k start mid last :
  step P (exec P k) promote start = Ok (Normal,mid) ->
  At "pls_arm" (Datatypes.S k) promote start ->
  step P (exec P k) (reserve 4 3) mid = Ok (Normal,last) ->
  At "pls_arm" (Datatypes.S k) (reserve 4 3) mid ->
  Published k (State (heap last) (localsInit [locals last 4;locals last 3])).
Proof.
  intros Run Site Store Commit.
  pose proof (AguaLPendingTempListAfterPiTier.capacity input pins _ _ _ _ Commit eq_refl) as Cap.
  destruct (AguaLPendingSliceArmSite.arm _ _ "pls_arm" k (Var 4) (Var 3) mid
      (locals mid 4) (locals mid 3) eq_refl Commit eq_refl eq_refl Cap) as [Tier Room].
  pose proof (pool_room_small _ _ _ (proj1 Cap) Room) as End.
  pose proof (eq_trans Tier (AguaLPendingTempListAfterPiHigh.high _ _ _ _ _ _ _ Commit)) as High.
  cbn [reserve step evalE bind] in Store.
  destruct (bound (W 0) (words (heap mid) (tier0 1)));[|discriminate Store].
  injection Store as Last. subst last.
  destruct (AguaLPendingPinReadLevel.called k [5%nat] "promote_l_pool" [Var 0;Var 2;Var 3;Var 4] start _ Run)
    as (args & vs & after & Args & Call & Result).
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args mid.
  rewrite invoke_from_run in Call.
  destruct (run P k "promote_l_pool"
      [locals start 0;locals start 2;locals start 3;locals start 4] (heap start))
    as [[rs out]|err] eqn:Completed; [|discriminate Call].
  injection Call as Values After. subst vs after.
  exists start,rs,out. split;[|reflexivity].
  exact (conj Site (conj eq_refl (conj eq_refl (conj Completed (conj High End))))).
Qed.
Lemma arm k s : Scope "pls_arm" k (body AguaCheckerSourceFn1303) s.
Proof.
  cbn [body AguaCheckerSourceFn1303].
  do 7 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[apply plain;reflexivity|]. intros mid Run Site.
  split;[apply plain;reflexivity|]. intros last Store Commit.
  split;[|intros;exact I]. intros _ vs Args.
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst vs.
  exact (completion _ _ _ _ Run Site Store Commit).
Qed.
Lemma enter owner fd k s : lookup P owner = Some fd -> Scope owner k (body fd) s.
Proof.
  intro Lookup. pose proof (closed _ checked _ _ Lookup) as Checked.
  apply orb_true_iff in Checked as [Special|Quiet];[|exact (plain _ _ _ _ Quiet)].
  unfold special in Special. apply String.eqb_eq in Special. subst owner.
  rewrite AguaLPendingSlicePromote.code in Lookup. injection Lookup as Eq. subst fd.
  exact (arm k s).
Qed.
Theorem reached owner n c s : At owner n c s ->
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct abiFuelM as [|j];[exact I|]. exact (enter _ _ _ _ Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (plain _ _ _ _ IH).
  - destruct k;[exact I|exact IH].
  - destruct k;[exact I|exact (enter _ _ _ _ Lookup)].
Qed.
Theorem published owner k outputs args s values :
  At owner (Datatypes.S k) (Call outputs "pi_ls" args) s ->
  evalArgs args s = Ok values -> Published k (State (heap s) (localsInit values)).
Proof. intro Path. exact (reached _ _ _ _ Path eq_refl values). Qed.
End Loaded.
End AguaLPendingTempListAfterPiArm.
Print Assumptions AguaLPendingTempListAfterPiArm.checked
  AguaLPendingTempListAfterPiArm.published.
