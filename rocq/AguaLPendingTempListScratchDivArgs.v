(** Track both arguments to div_step and the three mutating
    primitives. The first physical offset is at least the active
    cursor. The second argument is the checked remainder length. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLPendingTempListAfterDivFlow AguaLPendingPoolDivLoops AguaLPendingPoolDiv
  AguaLPendingSliceSingle AguaCheckerSourcePart033 AguaCheckerSourcePart013.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLPendingPoolDivLoops.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchDivArgs.
Local Notation P := AguaCheckerSourceProgram.
Local Notation watch := AguaLPendingTempListAfterDivFlow.watch.
Local Notation noDiv := AguaLPendingTempListAfterDivFlow.quiet.
Definition Window ptr len s :=
  Below s <= U (poolIndex (locals s ptr)) /\ U (locals s len) < 1099511627776.
Fixpoint Route k c s {struct c} : Prop := match c with
  | Seq a b => Route k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Route k b t
  | Ite _ a b => Route k a s /\ Route k b s
  | While _ a => exists Q : state -> Prop, Q s /\ Keeps Q a /\ forall n u, Q u -> Route n a u
  | Call _ f es => watch f = true -> forall vs, evalArgs es s = Ok vs ->
      Window 0 1 (State (heap s) (localsInit vs))
  | _ => True
  end.
Lemma silent k c s : noDiv c = true -> Route k c s.
Proof.
  revert k s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros k s Good;unfold AguaLPendingTempListAfterDivFlow.quiet in Good;
    cbn [AguaLPendingTempListAfterDivFlow.passes] in Good;cbn [Route];try exact I.
  - apply andb_true_iff in Good as [A B]. split;[exact (IHa k s A)|intros;exact (IHb k _ B)].
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - exists (fun _ => True). split;[exact I|]. split;[intros n u v _ _;exact I|].
    intros n u _. exact (IH n u Good).
  - intro Yes. rewrite Yes in Good. discriminate.
Qed.
Definition starts p l es := match es with
  | Var x :: Var y :: _ => Nat.eqb p x && Nat.eqb l y
  | _ => false
  end.
Fixpoint checked p l c := match c with
  | Seq a b => checked p l a && checked p l b && (protected [p;l] a || noDiv b)
  | Ite _ a b => checked p l a && checked p l b
  | While _ a => checked p l a && protected [p;l] a
  | Call _ f es => negb (watch f) || starts p l es
  | _ => true
  end.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Lemma keep p l c : protected [p;l] c = true -> Keeps (Window p l) c.
Proof.
  intros Yes k s t Start Run.
  destruct (scratch_frame _ _ _ _ _ Yes Run) as [Loc [Top _]].
  unfold Window. rewrite Top,(Loc p (or_introl eq_refl)),
    (Loc l (or_intror (or_introl eq_refl))). exact Start.
Qed.
Lemma tracked p l k c s :
  checked p l c = true -> Window p l s -> Route k c s.
Proof.
  revert k s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros k s Good Start;cbn [checked] in Good;cbn [Route];try exact I.
  - apply andb_true_iff in Good as [Both Safe]. apply andb_true_iff in Both as [A B].
    split;[exact (IHa _ _ A Start)|]. intros t Run. apply orb_true_iff in Safe as [Fixed|Done].
    + exact (IHb _ _ B (keep _ _ _ Fixed _ _ _ Start Run)).
    + exact (silent _ _ _ Done).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa _ _ A Start) (IHb _ _ B Start)).
  - apply andb_true_iff in Good as [A Safe]. exists (Window p l).
    split;[exact Start|]. split;[exact (keep _ _ _ Safe)|].
    intros n u Before. exact (IH _ _ A Before).
  - intros Yes vs Eval. rewrite Yes in Good.
    destruct args as [|a [|b args]];[discriminate Good|destruct a;discriminate Good|].
    destruct a;try discriminate Good. destruct b;try discriminate Good.
    cbn [negb orb starts] in Good. apply andb_true_iff in Good as [Ptr Len].
    apply Nat.eqb_eq in Ptr. apply Nat.eqb_eq in Len. subst p l.
    cbn [evalArgs evalE bind] in Eval. destruct (bind_ok Eval) as [tail [Rest Done]].
    destruct (bind_ok Rest) as [last [_ Next]]. injection Next as A. subst tail.
    injection Done as B. subst vs. exact Start.
Qed.
Lemma bounds m n p :
  Capacity m -> U n <= U (free m) -> U p <= U (sub (free m) n) ->
  U (poolIndex (poolTop m)) <= U (poolIndex (add (poolTop m) n)) /\ U p < 1099511627776.
Proof.
  intros Cap A B. pose proof (pool_room_small _ _ _ (proj1 Cap) (fits _ _ Cap A)) as Fit.
  pose proof (limit _ Cap). pose proof (pool_index_bound (poolTop m)). pose proof (U_range n).
  rewrite sub_unsigned,Z.mod_small in B by (pose proof (U_range (free m));lia).
  rewrite pool_slice_index by exact Fit. split;[apply monotone;lia|lia].
Qed.
Local Ltac assign_step :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Local Ltac header :=
  split;[exact I|];intros u Read;rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read);
  assign_step;assign_step.
Lemma start_div k s :
  Capacity (heap s) -> Route k (body AguaCheckerSourceFn1065) s.
Proof.
  intro Cap. rewrite AguaLPendingPoolDiv.layout. unfold AguaLPendingPoolDiv.reserve.
  header. split;[apply silent;reflexivity|]. intros t Branch.
  rewrite (AguaLPendingSliceSingle.stopped_branch _ _ _ _ _ _ _ _ Branch).
  assign_step. split;[apply silent;reflexivity|]. intros a Guard.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Guard) as [Eq Test]. subst a.
  split;[apply silent;reflexivity|]. intros b Check.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Check) as [Same More]. subst b.
  cbn [evalC evalCmp evalE bind] in Test,More.
  injection Test as A. injection More as B. apply Z.ltb_ge in A. apply Z.ltb_ge in B.
  assign_step. apply (tracked 6%nat 5%nat);[reflexivity|].
  exact (bounds (heap s) (locals s 1) (add (locals s 3) (W 1)) Cap A B).
Qed.
Lemma start_step k s : Window 0 1 s -> Route k (body AguaCheckerSourceFn0439) s.
Proof. intro Before. apply (tracked 0%nat 1%nat);[reflexivity|exact Before]. Qed.
End AguaLPendingTempListScratchDivArgs.
