(** Five one-word reservations. A reached control write follows a
    successful store in the selected tier. The store gives a strict
    physical bound, including for the subtraction form in str_ls1. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLBceState AguaLArenaMemory AguaLArenaPool AguaLArenaSlots
  AguaLStrLs1Pool AguaLPendingLqPath AguaLPendingPoolSucc AguaLPendingPoolLists
  AguaLPendingPoolPow AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceFrontier AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceResidue AguaLPendingDriver
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaCheckerSourcePart034
  AguaCheckerSourcePart035 AguaCheckerSourcePart045 AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLBceState AguaLArenaMemory AguaLArenaPool AguaLArenaSlots
  AguaLPendingLqPath AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceFrontier AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceResidue AguaLPendingDriver
  AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceSingle.
Local Notation P := AguaCheckerSourceProgram.
Definition single name := existsb (String.eqb name)
  ["nat_pow";"nat_pred_lit";"nat_succ_lit";"rom_lit";"str_ls1"].
Definition Fits s x y :=
  Valid (heap s) -> Flag (heap s) = W 0 ->
  poolTier x = W 0 /\
  U (poolIndex x) + U y <= Z.of_nat (List.length (words (heap s) (tier0 0))).
Definition Write c s :=
  forall b d x y,
    c = St64 1 (Const (W 0)) (Binary BAdd b d) ->
    evalE b s = Ok x -> evalE d s = Ok y -> Fits s x y.
Fixpoint clean c :=
  match c with
  | Seq a b | Ite _ a b => clean a && clean b
  | While _ a => clean a
  | St64 _ _ _ => false
  | _ => true
  end.
Fixpoint Validated k c s {struct c} : Prop :=
  match c with
  | Seq a b => Validated k a s /\ forall mid,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,mid) -> Validated k b mid
  | Ite _ a b => Validated k a s /\ Validated k b s
  | While _ a => clean a = true
  | St64 _ _ _ => Write c s
  | _ => True
  end.
Lemma silent k c s : clean c = true -> Validated k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [clean] in Good; cbn [Validated]; try exact I; try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
Qed.
Definition publish j := St64 1 (Const (W 0)) (Binary BAdd (Var j) (Const (W 1))).
Lemma low_tier : tierA 0 (W 0) = tier0 0.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U add sub X64Words.eqb set64 exec invoke.
Lemma stored k j a b c tail s :
  clean tail = true ->
  locals s j = poolTop (heap s) ->
  evalE a s = Ok (poolTier (locals s j)) ->
  evalE b s = Ok (poolIndex (locals s j)) ->
  Validated k (Seq (St64T 0 a b c) (Seq (publish j) tail)) s.
Proof.
  intros Suffix Top Tier Index. split; [exact I|]. intros t Store.
  split; [|intros u _;exact (silent k tail u Suffix)].
  intros base n x y Eq A B. try unfold publish in Eq. injection Eq as Left Right. subst base n.
  cbn [step] in Store. rewrite Tier in Store. cbn [bind] in Store.
  rewrite Index in Store. cbn [bind] in Store.
  destruct (evalE c s) as [data|err]; cbn [bind] in Store; [|discriminate].
  destruct (bound (poolIndex (locals s j))
    (words (heap s) (tierA 0 (poolTier (locals s j))))) eqn:Space; [|discriminate].
  injection Store as Last. subst t.
  cbn [evalE setHeap locals] in A,B. injection A as X. injection B as Y. subst x y.
  unfold Fits. cbn [heap setHeap]. intros [Low _] Off.
  assert (Tag : poolTier (locals s j) = W 0).
  { specialize (Low Off). unfold poolTop in Low.
    rewrite read_word_set64_other in Low by discriminate. rewrite Top. exact Low. }
  split; [exact Tag|]. rewrite size_set64,one_unsigned.
  unfold bound in Space. apply Z.ltb_lt in Space. rewrite Tag,low_tier in Space.
  change (U (poolIndex (locals s j)) < Z.of_nat (List.length (words (heap s) (tier0 0)))) in Space.
  lia.
Qed.
Lemma stopped k cond value s t :
  step P (exec P k) (Ite cond (Stop value) Skip) s = Ok (Normal,t) -> t = s.
Proof.
  intro Run. cbn [step] in Run. destruct (evalC cond s) as [[|]|err]; cbn [step bind] in Run;
    [destruct (evalE value s);discriminate|injection Run as Eq; symmetry;exact Eq|discriminate].
Qed.
Definition branch cond outs f args es :=
  Ite cond (Seq (Call outs f args) (Return es)) Skip.
Lemma stopped_branch k cond outs f args es s t :
  step P (exec P k) (branch cond outs f args es) s = Ok (Normal,t) -> t = s.
Proof.
  intro Run. cbn [branch step] in Run.
  destruct (evalC cond s) as [[|]|err]; cbn [step bind] in Run;
    [|injection Run as Eq;symmetry;exact Eq|discriminate].
  destruct (bind_ok Run) as [[sig u] [_ Tail]]. destruct sig; try discriminate Tail.
  destruct (bind_ok Tail) as [vs [_ Bad]]. discriminate.
Qed.
Local Ltac start_proof j :=
  split; [exact I|]; intros a Read;
  rewrite (AguaLPendingSliceDirect.loaded _ j _ _ Read);
  split; [exact I|]; intros b SetTier; cbn [step evalE bind] in SetTier; injection SetTier as B; subst b;
  split; [exact I|]; intros c SetIndex; cbn [step evalE bind] in SetIndex; injection SetIndex as C; subst c;
  split; [apply silent;reflexivity|]; intros d Guard; rewrite (stopped _ _ _ _ _ Guard).
Lemma entry owner fd k s :
  single owner = true -> lookup P owner = Some fd -> Validated k (body fd) s.
Proof.
  intros Pick Find. unfold single in Pick.
  apply existsb_exists in Pick as [f [Names Equal]]. apply String.eqb_eq in Equal. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction.
  - rewrite AguaLPendingPoolPow.code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1110]. start_proof (3%nat). apply stored;reflexivity.
  - rewrite AguaLPendingPoolSucc.pred_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1113]. start_proof (2%nat). apply stored;reflexivity.
  - rewrite AguaLPendingPoolSucc.succ_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1120]. start_proof (2%nat). apply stored;reflexivity.
  - rewrite AguaLPendingPoolLists.rom_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1454]. start_proof (1%nat).
    split; [apply silent;reflexivity|]. intros e SkipAt.
    rewrite (stopped_branch _ _ _ _ _ _ _ _ SkipAt). apply stored; reflexivity.
  - rewrite AguaLPendingPoolLists.str_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1549]. start_proof (1%nat). apply stored;try reflexivity.
    change (Ok (sub (poolTop (heap s)) (evalBin BShl (poolTier (poolTop (heap s))) (W 40))) =
      Ok (poolIndex (poolTop (heap s)))).
    rewrite AguaLStrLs1Pool.source_index. reflexivity.
Qed.
Lemma reached input pins owner k c s :
  site abiFuelM (loaded input pins) owner k c s -> single owner = true -> Validated k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b; [exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - exact (silent _ _ _ (IH Pick)).
  - exact (IH Pick).
  - exact (entry _ _ _ _ Pick Lookup).
Qed.
Definition Remaining input pins :=
  forall owner k b d s x y,
    writer owner = true -> single owner = false ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
    evalE b s = Ok x -> evalE d s = Ok y -> Fits s x y.
Theorem room input pins : Remaining input pins -> Room input pins.
Proof.
  intros Rest owner k b d s x y Allowed Path Base Count.
  destruct (single owner) eqn:Pick.
  - exact (reached _ _ _ _ _ _ Path Pick b d x y eq_refl Base Count).
  - exact (Rest _ _ _ _ _ _ _ Allowed Pick Path Base Count).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> Remaining input pins -> Arithmetic input pins -> Ready m.
Proof.
  intros Hand Other Math.
  exact (AguaLPendingSliceResidue.ready _ _ _ _ Hand
    (targets _ _ (room input pins Other)) Math).
Qed.
End AguaLPendingSliceSingle.
Print Assumptions AguaLPendingSliceSingle.stored AguaLPendingSliceSingle.entry
  AguaLPendingSliceSingle.reached AguaLPendingSliceSingle.room AguaLPendingSliceSingle.ready.
