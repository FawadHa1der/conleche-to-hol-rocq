(** Every successful arm of rom_level tests the handle before
    returning. The only store into stack array 138 gets that same
    value from the caller's shifted locals. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingExprRows AguaLPendingPinReadLevel AguaLPendingWorkerLevelRead
  AguaLPendingTempHandles AguaLPendingTempIntern AguaLPendingLqPath AguaLProtectedArray
  AguaCheckerSourcePart045 AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLPendingTempHandles
  AguaLPendingLqPath AguaLProtectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterRomRead.
Local Notation P := AguaCheckerSourceProgram.
Lemma vector_code : lookup P "rom_lvls_go" = Some AguaCheckerSourceFn1455.
Proof. reflexivity. Qed.
Lemma push_code : lookup P "stk_push" = Some AguaCheckerSourceFn1539.
Proof. reflexivity. Qed.
Definition special owner := String.eqb owner "rom_lvls_go" || String.eqb owner "stk_push".
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "stk_push")
  | _ => arraySafeb 138 (fun _ => false) c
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
Lemma guarded k f args cursor s r t :
  step P (exec P k) (Seq (Call [2%nat] f args)
    (Seq (Ite (Compare Ule (Const (W 4294967296)) (Var 2)) (Stop (Const (W 0))) Skip)
      (Return [Var 2;cursor]))) s = Ok (r,t) ->
  Low (hd (W 0) (retVal r)).
Proof.
  intro Run. destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run) as (u & _ & Tail).
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Tail) as [Bound Result].
  change (Ok (U (W 4294967296) <=? U (locals u 2)) = Ok false) in Bound.
  injection Bound as Narrow. rewrite AguaLPendingTempIntern.limit in Narrow.
  cbn [step] in Result. destruct (bind_ok Result) as [values [Eval Done]].
  cbn [evalArgs evalE bind] in Eval. destruct (bind_ok Eval) as [more [_ Reply]].
  injection Reply as Same. subst values. injection Done as Flag Last. subst r.
  exact (proj1 (Z.leb_gt _ _) Narrow).
Qed.
Theorem level k s xs vs t :
  invoke P (exec P k) "rom_level" xs s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingPinReadLevel.code Run)
    as (r & last & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1451] in Body.
  destruct (AguaLPendingPinReadLevel.tagged _ _ _ _ _ _ _ Body) as (a & _ & Test).
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Test eq_refl) as [[_ Zero]|[_ Other]].
  { exact (guarded _ _ _ _ _ _ _ Zero). }
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Other eq_refl) as [[_ Param]|[_ More]].
  { destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Param) as (b & _ & Return).
    exact (guarded _ _ _ _ _ _ _ Return). }
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ More) as (v & _ & Branch).
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Branch eq_refl) as [[_ Succ]|[_ Pair]].
  { exact (guarded _ _ _ _ _ _ _ Succ). }
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Pair) as (w & _ & Last).
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Last eq_refl) as [[_ Max]|[_ Check]].
  - exact (guarded _ _ _ _ _ _ _ Max).
  - exact (guarded _ _ _ _ _ _ _ (proj2 (AguaLPendingExprRows.guard _ _ _ _ _ _ Check))).
Qed.

Definition Primitive c s :=
  arraySafeb 138 (fun _ => false) c = true \/
  exists j e, c = St64 138 j e /\ (forall v, evalE e s = Ok v -> Low v).
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => f = "stk_push" -> forall vs, evalArgs es s = Ok vs ->
      Low (localsInit vs 0)
  | _ => Primitive c s
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];
     try (left;exact Safe).
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq. subst f. discriminate Safe.
Qed.
Lemma vector k s : Scope k (body AguaCheckerSourceFn1455) s.
Proof.
  cbn [body AguaCheckerSourceFn1455]. split;[apply plain;reflexivity|]. intros a _.
  split;[apply plain;reflexivity|]. intros b Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & mid & _ & Call & End). subst b.
  split;[|intros;apply plain;reflexivity]. intros _ vs Eval.
  cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst vs.
  exact (level _ _ _ _ _ Call).
Qed.
Lemma push k s : Low (locals s 0) -> Scope k (body AguaCheckerSourceFn1539) s.
Proof.
  intro Small. cbn [body AguaCheckerSourceFn1539].
  split;[apply plain;reflexivity|]. intros a Read.
  cbn [step] in Read. destruct (bind_ok Read) as [v [_ End]]. injection End as Eq. subst a.
  split;[apply plain;reflexivity|]. intros b Guard.
  cbn [step] in Guard. destruct (bind_ok Guard) as [[|] [_ Tail]];[discriminate Tail|].
  injection Tail as Eq. subst b. split;[|intros;apply plain;reflexivity].
  right. do 2 eexists. split;[reflexivity|]. intros w Eval.
  change (Ok (locals s 0) = Ok w) in Eval. injection Eval as Eq. subst w. exact Small.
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
    + apply String.eqb_eq in Lists. subst f. rewrite vector_code in Lookup.
      injection Lookup as Eq. subst fd. exact (vector _ _).
    + apply String.eqb_eq in Copy. subst f. rewrite push_code in Lookup.
      injection Lookup as Eq. subst fd. apply push. exact (IH eq_refl values Args).
Qed.
End Root.
End AguaLPendingTempListAfterRomRead.
Print Assumptions AguaLPendingTempListAfterRomRead.checked
  AguaLPendingTempListAfterRomRead.level
  AguaLPendingTempListAfterRomRead.path.
