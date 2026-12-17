(** Recover the exact loaded stack at stk_pool. Only CTL[131]
    is restored between the returned allocation and intern_ls.
    The stack invariant also covers every reached copy store. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingPinReadLevel
  AguaLPendingPinReach AguaLPendingPinStack AguaLPendingTempListFresh
  AguaLPendingTempListAfterRomStack AguaLPendingTempListAfterRomCopy
  AguaLPendingTempHandles AguaLPendingTempListAfterCells
  AguaCheckerSourceProgram AguaCheckerSourcePart045 AguaCheckerSourcePart048.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempListFresh
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterRomPaths.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Inside := AguaLPendingTempListAfterCells.Inside.
Local Opaque AguaCheckerSourceProgram W U exec invoke ld64 set64 bound.
Fixpoint copies c := match c with
  | Seq a b | Ite _ a b => copies a && copies b
  | While _ a => copies a
  | St64T _ _ _ (Ld64 a _) => Nat.eqb a 138
  | St64T _ _ _ _ => false
  | _ => true
  end.
Lemma checked : copies (body AguaCheckerSourceFn1538) = true.
Proof. reflexivity. Qed.
Lemma store_shape fuel initial owner n c s :
  site fuel initial owner n c s -> owner = "stk_pool" -> copies c = true.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - specialize (IH Which). cbn [copies] in IH. apply andb_true_iff in IH. exact (proj1 IH).
  - specialize (IH Which). cbn [copies] in IH. apply andb_true_iff in IH. exact (proj2 IH).
  - specialize (IH Which). cbn [copies] in IH. apply andb_true_iff in IH.
    destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH Which).
  - exact (IH Which).
  - subst f. rewrite AguaLPendingPinStack.stack_code in Lookup.
    injection Lookup as Eq. subst fd. exact checked.
Qed.
Lemma expression e :
  (match e with Ld64 a _ => Nat.eqb a 138 | _ => false end) = true ->
  exists i, e = Ld64 138 i.
Proof.
  destruct e as [w|x|op l d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|source j|z tier j|z tier j high];
    try discriminate.
  intro Valid. apply Nat.eqb_eq in Valid. subst z. exists j. reflexivity.
Qed.

Section Root.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Theorem store k a tier j e s v :
  At "stk_pool" k (St64T a tier j e) s ->
  evalE e s = Ok v -> Low v.
Proof.
  intros Path Eval. pose proof (store_shape _ _ _ _ _ _ Path eq_refl) as Good.
  destruct (expression e Good) as [i Eq]. subst e. cbn [evalE] in Eval.
  destruct (bind_ok Eval) as [slot [_ Read]].
  exact (AguaLPendingTempListAfterRomStack.read _ _ _
    (AguaLPendingTempListAfterRomStack.loaded_stack _ _ _ _ _ _ _ Path) Read).
Qed.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_ls")
  | _ => true
  end.
Fixpoint Scope (k:nat) c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At "rom_levels" (Datatypes.S k) a s -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => quiet a = true
  | Call _ f es => f = "intern_ls" -> forall o n,
      evalArgs es s = Ok [o;n] -> Inside o n -> Payload (heap s) o n
  | _ => True
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - intro Eq. subst f. discriminate Safe.
Qed.
Lemma restore k s t :
  step P (exec P k) (St64 1 (Const (W 131)) (Var 2)) s = Ok (Normal,t) ->
  locals t = locals s /\
  (forall o n, Payload (heap s) o n -> Payload (heap t) o n).
Proof.
  intro Run. cbn [step evalE bind] in Run.
  destruct (bound (W 131) (words (heap s) (tier0 1)));[|discriminate Run].
  injection Run as End. subst t. split;[reflexivity|].
  intros o n Before. unfold Payload. cbn [setHeap heap].
  rewrite (words_same (heap s) _ o n); [exact Before|].
  intro u. apply words_set64_other. discriminate.
Qed.
Lemma rom k s : Scope k (body AguaCheckerSourceFn1452) s.
Proof.
  cbn [body AguaCheckerSourceFn1452].
  do 4 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[apply plain;reflexivity|]. intros mid Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & after & Args & Call & End).
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args mid.
  pose proof (AguaLPendingTempListAfterRomStack.loaded_stack _ _ _ _ _ _ _ Path) as Stack.
  destruct (AguaLPendingTempListAfterRomCopy.stack _ _ _ _ _ _ Stack Call) as [Values Width].
  subst replies.
  split;[apply plain;reflexivity|]. intros last Store _.
  destruct (restore _ _ _ Store) as [Back Keep].
  split;[|intros;apply plain;reflexivity].
  intros _ o n Read. cbn [evalArgs evalE bind] in Read. rewrite Back in Read.
  cbn [setLocs setLoc locals hd Nat.eqb] in Read.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Call) in Read.
  injection Read as Off Len. subst o n. intro Room. apply Keep. exact (Width Room).
Qed.
Lemma reached owner n c s : At owner n c s ->
  owner = "rom_levels" -> match n with O => True | Datatypes.S k => Scope k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - exact (proj1 (IH Which)).
  - subst owner. exact (proj2 (IH eq_refl) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (plain _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - subst f. rewrite AguaLPendingPinReach.rom_levels_code in Lookup.
    injection Lookup as Eq. subst fd. destruct k;[exact I|exact (rom _ _)].
Qed.
Theorem payload k outputs args s o n :
  At "rom_levels" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] -> Inside o n -> Payload (heap s) o n.
Proof. intro Path. exact (reached _ _ _ _ Path eq_refl eq_refl o n). Qed.
End Root.
End AguaLPendingTempListAfterRomPaths.
Print Assumptions AguaLPendingTempListAfterRomPaths.store
  AguaLPendingTempListAfterRomPaths.payload.
