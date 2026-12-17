(** Every write to pin array 128 stores a checked word. The writes
    by rom_names_to use guarded rom_name results. The reserved
    handles have separate guards before the final four stores. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingExprRows AguaLPendingPinReadLevel AguaLPendingWorkerLevelRead
  AguaLPendingTempHandles AguaLPendingTempIntern AguaLPendingLqPath AguaLProtectedArray
  AguaCheckerSourcePart045 AguaCheckerSourcePart025 AguaLPendingPinReach AguaLPendingSliceBypass AguaLPendingTempListAfterRomRead AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLPendingTempHandles
  AguaLPendingLqPath AguaLProtectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchPinWrites.
Local Notation P := AguaCheckerSourceProgram.
Lemma names_code : lookup P "rom_names_to" = Some AguaCheckerSourceFn1457.
Proof. reflexivity. Qed.
Definition special owner := String.eqb owner "rom_names_to" || String.eqb owner "intern_reserved_pins".
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ _ _ => true
  | _ => arraySafeb 128 (fun _ => false) c
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.

Lemma returned k s xs vs t :
  invoke P (exec P k) "rom_name" xs s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingPinReach.rom_name_code Run)
    as (r & last & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1456] in Body.
  destruct (AguaLPendingPinReadLevel.tagged _ _ _ _ _ _ _ Body) as (a & _ & Test).
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Test eq_refl) as [[_ Zero]|[_ More]].
  { exact (AguaLPendingTempListAfterRomRead.guarded _ _ _ _ _ _ _ Zero). }
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ More) as (b & _ & Tail).
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Tail) as (c & _ & Branch).
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Branch eq_refl) as [[_ Str]|[_ Num]].
  - destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Str) as (d & _ & Finish).
    exact (AguaLPendingTempListAfterRomRead.guarded _ _ _ _ _ _ _ Finish).
  - exact (AguaLPendingTempListAfterRomRead.guarded _ _ _ _ _ _ _
      (proj2 (AguaLPendingExprRows.guard _ _ _ _ _ _ Num))).
Qed.
Definition Primitive c s :=
  arraySafeb 128 (fun _ => false) c = true \/
  exists j e, c = St64 128 j e /\ (forall v, evalE e s = Ok v -> Low v).
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ _ _ => True
  | _ => Primitive c s
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];
     try exact I;try (left;exact Safe).
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
Qed.

Lemma write k s x e : Low (locals s x) -> Scope k (St64 128 e (Var x)) s.
Proof.
  intro Width. right. do 2 eexists. split;[reflexivity|].
  intros v Eval. change (Ok (locals s x) = Ok v) in Eval.
  injection Eval as Eq. subst v. exact Width.
Qed.
Lemma names k s : Scope k (body AguaCheckerSourceFn1457) s.
Proof.
  cbn [body AguaCheckerSourceFn1457]. split;[apply plain;reflexivity|]. intros a _.
  split;[apply plain;reflexivity|]. intros b Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & mid & _ & Call & End). subst b.
  split;[apply write;exact (returned _ _ _ _ _ Call)|intros;apply plain;reflexivity].
Qed.
Lemma pass k x s t : step P (exec P k)
    (Ite (Compare Ule (Const (W 4294967296)) (Var x)) (Stop (Const (W 0))) Skip)
    s = Ok (Normal,t) -> t = s /\ Low (locals s x).
Proof.
  intro Run. cbn [step evalC evalCmp evalE bind] in Run.
  destruct (U (W 4294967296) <=? U (locals s x)) eqn:Test;cbn [bind step evalE] in Run;
    [discriminate Run|].
  injection Run as Eq. subst t. rewrite AguaLPendingTempIntern.limit in Test.
  exact (conj eq_refl (proj1 (Z.leb_gt _ _) Test)).
Qed.
Lemma previous k x f args s t :
  step P (exec P k) (Call [x] f args) s = Ok (Normal,t) ->
  forall j, Nat.eqb j x = false -> locals t j = locals s j.
Proof.
  intros Run j Diff.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & mid & _ & Call & End). subst t.
  cbn [setLocs setLoc locals]. rewrite Diff,(@invoke_locals _ _ _ _ _ _ _ Call). reflexivity.
Qed.
Lemma same k j e s t :
  step P (exec P k) (St64 128 j e) s = Ok (Normal,t) -> locals t = locals s.
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [idx [_ Rest]].
  destruct (bind_ok Rest) as [v [_ Done]].
  destruct (bound idx (words (heap s) (tier0 128)));[|discriminate Done].
  injection Done as End. subst t. reflexivity.
Qed.
Local Ltac skip_prefix := split;[apply plain;reflexivity|];intros ? _.
Local Ltac checked_value Width :=
  let t := fresh "next" in let Test := fresh "Test" in let Eq := fresh "Eq" in
  split;[apply plain;reflexivity|];intros t Test;
  destruct (pass _ _ _ _ Test) as [Eq Width];subst t.
Lemma reserved k s : Scope k (body AguaCheckerSourceFn0830) s.
Proof.
  cbn [body AguaCheckerSourceFn0830]. do 4 skip_prefix. checked_value Ls.
  split;[apply plain;reflexivity|]. intros a A. checked_value Zero.
  split;[apply plain;reflexivity|]. intros b B. checked_value Succ.
  split;[apply plain;reflexivity|]. intros c C. checked_value Sort.
  split;[apply write|].
  { rewrite (previous _ _ _ _ _ _ C 1%nat eq_refl),(previous _ _ _ _ _ _ B 1%nat eq_refl),
      (previous _ _ _ _ _ _ A 1%nat eq_refl). exact Ls. }
  intros d D. split;[apply write|].
  { rewrite (same _ _ _ _ _ D),(previous _ _ _ _ _ _ C 2%nat eq_refl),
      (previous _ _ _ _ _ _ B 2%nat eq_refl). exact Zero. }
  intros e E. split;[apply write|].
  { rewrite (same _ _ _ _ _ E),(same _ _ _ _ _ D),(previous _ _ _ _ _ _ C 3%nat eq_refl).
    exact Succ. }
  intros f F. split;[|intros;apply plain;reflexivity].
  right. do 2 eexists. split;[reflexivity|]. intros v Eval.
  change (Ok (W 1) = Ok v) in Eval. injection Eval as Eq. subst v.
  unfold Low. rewrite X64Words.U_W. reflexivity.
Qed.
Section Root.
Variable fuel : nat.
Variable initial : mem.
Local Notation site := (Reach "check_a" fuel [W 0] initial).
Definition At n c s :=
  match n with O => True | Datatypes.S k => Scope k c s end.
Lemma path owner n c s : site owner n c s -> At n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|]. apply plain.
    destruct (proj1 (orb_true_iff _ _) (closed _ checked _ _ Lookup)) as [Bad|Clear].
    + discriminate Bad.
    + exact Clear.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ Clear)].
    unfold special in Special. apply orb_true_iff in Special as [Lists|Copy].
    + apply String.eqb_eq in Lists. subst f. rewrite names_code in Lookup.
      injection Lookup as Eq. subst fd. exact (names _ _).
    + apply String.eqb_eq in Copy. subst f. rewrite AguaLPendingSliceBypass.reserve in Lookup.
      injection Lookup as Eq. subst fd. exact (reserved _ _).
Qed.
End Root.
End AguaLPendingTempListScratchPinWrites.
Print Assumptions AguaLPendingTempListScratchPinWrites.returned AguaLPendingTempListScratchPinWrites.path.
