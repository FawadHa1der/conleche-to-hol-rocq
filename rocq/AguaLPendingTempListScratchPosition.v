(** A position invariant local to reached arithmetic stores. Loop
    invariants may mention remaining fuel and use the actual guard
    and the complete normal body on the back edge. This allows a
    bound for nat_mul even with arbitrarily large operand lengths. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram
  AguaLPendingTempListAfterWrites.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchPosition.
Local Notation P := AguaCheckerSourceProgram.
Definition Below s := U (poolIndex (poolTop (heap s))).
Definition Position j s := forall x, evalE j s = Ok x -> Below s <= U x.
Definition Edge (Q:nat -> state -> Prop) test a :=
  forall k s t, Q (Datatypes.S k) s -> evalC test s = Ok true ->
    step P (exec P k) a s = Ok (Normal,t) -> Q k t.
Fixpoint Scope k c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While test a => exists Q : nat -> state -> Prop, Q k s /\ Edge Q test a /\
      forall n u, Q n u -> evalC test u = Ok true -> Scope n a u
  | St64T _ _ j e => AguaLPendingTempListAfterWrites.constant e = false -> Position j s
  | _ => True
  end.
Fixpoint clearStores c := match c with
  | Seq a b | Ite _ a b => clearStores a && clearStores b
  | While _ a => clearStores a
  | St64T _ _ _ e => AguaLPendingTempListAfterWrites.constant e
  | _ => true
  end.
Lemma quiet_scope k c s : clearStores c = true -> Scope k c s.
Proof.
  revert k s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros k s Good;cbn [clearStores] in Good;cbn [Scope];try exact I.
  - apply andb_true_iff in Good as [A B]. split;[exact (IHa k s A)|intros;exact (IHb k _ B)].
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - exists (fun _ _ => True). split;[exact I|]. split;[intros n u v _ _ _;exact I|].
    intros n u _ _. exact (IH n u Good).
  - intro No. rewrite Good in No. discriminate.
Qed.
Lemma guard k cond c s :
  (evalC cond s = Ok false -> Scope k c s) ->
  Scope k (Seq (Ite cond (Stop (Const (W 0))) Skip) c) s.
Proof.
  intro Next. split;[apply quiet_scope;reflexivity|]. intros t Run.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Run) as [Eq Test]. subst t.
  exact (Next Test).
Qed.
Lemma steady k test c s (Q:state -> Prop) :
  Q s -> Keeps Q c ->
  (forall n u, Q u -> evalC test u = Ok true -> Scope n c u) ->
  Scope k (While test c) s.
Proof.
  intros Start Keep More. exists (fun _ u => Q u). split;[exact Start|].
  split;[intros j u v Good _ Run;exact (Keep _ _ _ Good Run)|exact More].
Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Lemma monotone x d : U x < 1099511627776 -> U d <= 9223372036854775808 ->
  U x <= U (add x d).
Proof.
  intros Small Delta. pose proof (U_range x). pose proof (U_range d).
  rewrite add_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Lemma plus_bound a b : U a <= 4611686018427387904 -> U b <= 4611686018427387904 ->
  U (add a b) <= 9223372036854775808.
Proof.
  intros A B. pose proof (U_range a). pose proof (U_range b).
  rewrite add_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Lemma tested s i j :
  evalC (Compare Ult (Var i) (Var j)) s = Ok true -> U (locals s i) < U (locals s j).
Proof.
  cbn [evalC evalCmp evalE bind]. intro Test. injection Test as Smaller.
  exact (proj1 (Z.ltb_lt _ _) Smaller).
Qed.
Lemma offset s base i :
  Below s <= U (locals s base) -> U (locals s base) < 1099511627776 ->
  U (locals s i) <= 9223372036854775808 ->
  Position (Binary BAdd (Var base) (Var i)) s.
Proof.
  intros Before Limit Width x Eval.
  change (Ok (add (locals s base) (locals s i)) = Ok x) in Eval.
  injection Eval as Eq. subst x. exact (Z.le_trans _ _ _ Before (monotone _ _ Limit Width)).
Qed.
Lemma sum_offset s base a b :
  locals s base = poolIndex (poolTop (heap s)) ->
  U (locals s a) <= 4611686018427387904 -> U (locals s b) <= 4611686018427387904 ->
  Position (Binary BAdd (Var base) (Binary BAdd (Var a) (Var b))) s.
Proof.
  intros Base A B x Eval.
  change (Ok (add (locals s base) (add (locals s a) (locals s b))) = Ok x) in Eval.
  injection Eval as Eq. subst x. rewrite Base.
  exact (monotone _ _ (proj2 (pool_index_bound _)) (plus_bound _ _ A B)).
Qed.
Lemma limit m : Capacity m -> U (free m) < 1099511627776.
Proof.
  intro Cap. pose proof (pool_room_small _ _ _ (proj1 Cap)
    (fits m (free m) Cap (Z.le_refl _))).
  pose proof (pool_index_bound (poolTop m)). lia.
Qed.
Lemma scratch_frame k c s t xs :
  protected xs c = true ->
  step P (exec P k) c s = Ok (Normal,t) ->
  (forall j, In j xs -> locals t j = locals s j) /\ Below t = Below s /\
    poolIndex (poolTop (heap t)) = poolIndex (poolTop (heap s)).
Proof.
  intros Check Run. destruct (transfer _ _ _ _ _ Check Run) as [Loc [Top _]].
  split;[exact Loc|]. unfold Below. rewrite Top. split; reflexivity.
Qed.
End AguaLPendingTempListScratchPosition.
