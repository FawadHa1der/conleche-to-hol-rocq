(** Each ordinary scratch writer publishes using its actual entry cursor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBce AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLProtectedControlCell
  AguaLPendingMissScope AguaLPendingSliceSingle AguaLPendingSliceCopies AguaLPendingSliceCount
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceDirect AguaLPendingSliceGuards AguaLPendingSliceWrites
  AguaLPendingTempListAfterFrontierBase
  AguaCheckerSourcePart032 AguaCheckerSourcePart033 AguaCheckerSourcePart034 AguaCheckerSourcePart035 AguaCheckerSourcePart041 AguaCheckerSourcePart047 AguaCheckerSourcePart048
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLProtectedControlCell
  AguaLPendingSliceCopies AguaLPendingSliceCount.
Import AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiBase.
Local Notation P := AguaCheckerSourceProgram.
Local Notation exits := AguaLPendingMissScope.exits.
Local Notation clean := AguaLPendingSliceSingle.clean.
Definition reads f := AguaLPendingSliceGuards.readers f || String.eqb f "spn_pool".
Lemma readers : ControlClosed (W 0) reads P.
Proof. apply control_program_closed. vm_compute;reflexivity. Qed.
Definition Saved j s := locals s j = poolTop (heap s).
Definition untouched j c := unwritten j c && controlSafeb (W 0) reads c.
Fixpoint stays j c := match c with
  | Seq a b => exits b || (stays j a && stays j b)
  | Ite _ a b => stays j a && stays j b
  | While _ a => negb (AguaLBce.hasBrk a) && stays j a
  | _ => untouched j c
  end.
Definition writes j e := match e with
  | Binary BAdd (Var x) _ => Nat.eqb j x
  | _ => false
  end.
Fixpoint verified j c := match c with
  | Seq a b => verified j a && verified j b && (clean b || stays j a)
  | Ite _ a b => verified j a && verified j b
  | While _ a => clean a
  | St64 _ _ e => writes j e
  | _ => true
  end.
Local Opaque W U exec invoke.
Lemma unchanged j c : untouched j c = true -> Keeps (Saved j) c.
Proof.
  unfold untouched. intro Clear. apply andb_true_iff in Clear as [Safe Top].
  intros k s t Before Run.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  assert (Same : poolTop (heap t) = poolTop (heap s)).
  { exact (exec_control_preserved _ _ _ _ readers
      c s Normal t Top (eq_trans (exec_unroll P k c s) Run)). }
  unfold Saved. rewrite Same,(post_locals Post _ (AguaLPendingSliceCopies.outside _ _ Safe)).
  exact Before.
Qed.
Lemma keeps j c : stays j c = true -> Keeps (Saved j) c.
Proof.
  induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intro Good;cbn [stays] in Good;try exact (unchanged _ _ Good).
  - apply orb_true_iff in Good as [Exit|Both].
    + intros k s t _ Run. destruct (seq_normal _ _ _ _ _ Run) as (u & _ & Tail).
      exact (False_rect _ (AguaLPendingMissScope.no_normal _ _ _ _ Exit Tail)).
    + apply andb_true_iff in Both as [A B]. exact (sequence _ _ _ (IHa A) (IHb B)).
  - apply andb_true_iff in Good as [A B]. exact (branch _ _ _ _ (IHa A) (IHb B)).
  - apply andb_true_iff in Good as [Breaks A]. apply negb_true_iff in Breaks.
    exact (loop _ _ _ Breaks (IH A)).
Qed.
Fixpoint Scope k c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => clean a = true
  | St64 _ _ e => forall b d x, e = Binary BAdd b d ->
      evalE b s = Ok x -> x = poolTop (heap s)
  | _ => True
  end.
Lemma silent k c s : clean c = true -> Scope k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good;cbn [AguaLPendingSliceSingle.clean] in Good;cbn [Scope];
    try exact I;try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split;[exact (IHa s A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
Qed.
Lemma scoped k j c s : verified j c = true -> Saved j s -> Scope k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good Start;cbn [verified] in Good;cbn [Scope];try exact I.
  - intros b d x Eq Eval. subst e. destruct b;try discriminate Good.
    cbn [writes] in Good. apply Nat.eqb_eq in Good. subst j.
    cbn [evalE] in Eval. injection Eval as Same. subst x. exact Start.
  - apply andb_true_iff in Good as [Pair Flow]. apply andb_true_iff in Pair as [A B].
    split;[exact (IHa s A Start)|]. intros t Run. apply orb_true_iff in Flow as [Done|Keep].
    + exact (silent _ _ _ Done).
    + exact (IHb t B (keeps _ _ Keep _ _ _ Start Run)).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A Start) (IHb s B Start)).
  - exact Good.
Qed.
Definition special owner := existsb (String.eqb owner)
  [ "nat_add";"nat_land";"nat_lor";"nat_mul";"nat_pow";"nat_pred_lit";"nat_shl";"nat_shr";"nat_sub";"nat_succ_lit";"nat_xor";"pool_room";"spn_ls";"str_ls1" ].
Lemma cases owner : AguaLPendingSliceWrites.writer owner = true ->
  AguaLPendingTempListAfterFrontierBase.low_writer owner = true \/
  owner = "pls_arm" \/ owner = "nat_divmod" \/ special owner = true.
Proof.
  unfold AguaLPendingSliceWrites.writer. intro Pick. apply existsb_exists in Pick as [f [Names Same]].
  apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;
    first [left;reflexivity|right;left;reflexivity|right;right;left;reflexivity|right;right;right;reflexivity].
Qed.
Lemma start k j tail s : verified j tail = true ->
  Scope k (Seq (AguaLPendingSliceDirect.load j) tail) s.
Proof.
  intro Yes. split;[exact I|]. intros t Run. apply (scoped _ _ _ _ Yes).
  rewrite (AguaLPendingSliceDirect.loaded _ _ _ _ Run).
  unfold Saved. cbn [setLoc locals heap]. rewrite Nat.eqb_refl. reflexivity.
Qed.
Local Ltac identify fn target H :=
  change (Some fn = Some target) in H;injection H as Eq;subst target.
Local Ltac skip_prefix := split;[apply silent;reflexivity|];intros ? _.
Lemma entry owner fd k s : special owner = true -> lookup P owner = Some fd ->
  Scope k (body fd) s.
Proof.
  unfold special. intros Pick Find. apply existsb_exists in Pick as [f [Names Same]].
  apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - identify AguaCheckerSourceFn1054 fd Find. cbn [body AguaCheckerSourceFn1054].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1080 fd Find. cbn [body AguaCheckerSourceFn1080].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1085 fd Find. cbn [body AguaCheckerSourceFn1085].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1089 fd Find. cbn [body AguaCheckerSourceFn1089].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1110 fd Find. cbn [body AguaCheckerSourceFn1110].
    apply (start _ 3%nat);reflexivity.
  - identify AguaCheckerSourceFn1113 fd Find. cbn [body AguaCheckerSourceFn1113].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1114 fd Find. cbn [body AguaCheckerSourceFn1114].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1116 fd Find. cbn [body AguaCheckerSourceFn1116].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1118 fd Find. cbn [body AguaCheckerSourceFn1118].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1120 fd Find. cbn [body AguaCheckerSourceFn1120].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1124 fd Find. cbn [body AguaCheckerSourceFn1124].
    apply (start _ 4%nat);reflexivity.
  - identify AguaCheckerSourceFn1315 fd Find. cbn [body AguaCheckerSourceFn1315].
    apply (start _ 1%nat);reflexivity.
  - identify AguaCheckerSourceFn1531 fd Find. cbn [body AguaCheckerSourceFn1531].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1549 fd Find. cbn [body AguaCheckerSourceFn1549].
    apply (start _ 1%nat);reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma reached owner k c s : At owner k c s -> special owner = true -> Scope k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b;[exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - exact (silent _ _ _ (IH Pick)).
  - exact (IH Pick).
  - exact (entry _ _ _ _ Pick Lookup).
Qed.
End Actual.
End AguaLPendingTempListPiBase.
Print Assumptions AguaLPendingTempListPiBase.cases AguaLPendingTempListPiBase.reached.
