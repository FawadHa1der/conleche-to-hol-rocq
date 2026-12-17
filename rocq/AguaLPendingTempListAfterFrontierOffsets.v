(** Store positions at and above the active cursor. The loop body
    receives the successful guard test. This is needed for the inner
    multiply/add loop, where local 4 is an arbitrary word before the
    comparison against the limb count. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingSliceSingle AguaLPendingSliceCopies
  AguaLPendingSliceDirect AguaLPendingSliceCount AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingSliceCopies AguaLPendingSliceCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierOffsets.
Local Notation P := AguaCheckerSourceProgram.
Definition helper f := String.eqb f "nat_mad" || String.eqb f "utf8_put".
Definition Base s :=
  locals s 0 = poolTop (heap s) /\
  U (poolIndex (locals s 0)) + U (locals s 1) < 1099511627776.
Definition Position a b s :=
  forall u x, evalE a s = Ok u -> evalE b s = Ok x -> PoolSmall (heap s) ->
    u = poolTier (poolTop (heap s)) /\ U (poolIndex (poolTop (heap s))) <= U x.
Fixpoint Scope k c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While test a => exists Q : state -> Prop, Q s /\ Keeps Q a /\
      forall n u, Q u -> evalC test u = Ok true -> Scope n a u
  | St64T _ a b _ => Position a b s
  | Call _ f args => helper f = true -> forall values, evalArgs args s = Ok values ->
      PoolSmall (heap s) -> Base (State (heap s) (localsInit values))
  | _ => True
  end.
Fixpoint silent c := match c with
  | Seq a b | Ite _ a b => silent a && silent b
  | While _ a => silent a
  | St64T _ _ _ _ => false
  | Call _ f _ => negb (helper f)
  | _ => true
  end.
Lemma quiet k c s : silent c = true -> Scope k c s.
Proof.
  revert k s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros k s Good;cbn [silent] in Good;cbn [Scope];try exact I;try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split;[exact (IHa k s A)|intros;exact (IHb k _ B)].
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - exists (fun _ => True). split;[exact I|]. split;[intros n u v _ _;exact I|].
    intros n u _ _. exact (IH n u Good).
  - intro Pick. rewrite Pick in Good. discriminate.
Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Lemma offset x n : U x + U n < 1099511627776 -> U x <= U (add x n).
Proof.
  intros Fit. pose proof (U_range x). pose proof (U_range n).
  rewrite add_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Lemma at_count s : Held 9 10 s ->
  Position (Var 9) (Binary BAdd (Var 10) (Var 3)) s.
Proof.
  intros (Top & Tag & Index & Room) u x Tier At Small.
  change (Ok (locals s 9) = Ok u) in Tier.
  change (Ok (add (locals s 10) (locals s 3)) = Ok x) in At.
  injection Tier as A. injection At as B. subst u x.
  rewrite <- Top,Tag,Index. split;[reflexivity|].
  exact (offset _ _ (pool_room_small _ _ _ Small (Room Small))).
Qed.
Lemma pass_count k xs f tail s : Held 9 10 s ->
  Scope k (Call xs f (Var 2 :: Var 3 :: tail)) s.
Proof.
  intros (Top & _ & _ & Room) Pick values Args Small.
  cbn [evalArgs evalE bind] in Args.
  destruct (evalArgs tail s) as [vs|err];[|discriminate]. injection Args as E. subst values.
  exact (conj Top (pool_room_small _ _ _ Small (Room Small))).
Qed.
Lemma through k c tail s : silent c = true -> Keeps (Held 9 10) c ->
  (forall t, Held 9 10 t -> Scope k tail t) ->
  Held 9 10 s -> Scope k (Seq c tail) s.
Proof.
  intros Clean Keep Next Start. split;[apply quiet;exact Clean|].
  intros t Run. exact (Next t (Keep _ s t Start Run)).
Qed.
Lemma past k c tail s : silent c = true -> fixed 9 10 c = true ->
  (forall t, Held 9 10 t -> Scope k tail t) ->
  Held 9 10 s -> Scope k (Seq c tail) s.
Proof. intros Clean Check. exact (through _ _ _ _ Clean (unchanged _ _ _ Check)). Qed.
Lemma start k s tail :
  locals s 3 = W 0 -> (forall t, Held 9 10 t -> Scope k tail t) ->
  Scope k (setup 9 10 tail) s.
Proof.
  intros Empty Next. unfold setup. split;[exact I|]. intros a Read.
  rewrite (AguaLPendingSliceDirect.loaded _ 2 _ _ Read).
  split;[exact I|]. intros b SetTier. cbn [step evalE bind] in SetTier. injection SetTier as B. subst b.
  split;[exact I|]. intros c SetIndex. cbn [step evalE bind] in SetIndex. injection SetIndex as C. subst c.
  split;[apply quiet;reflexivity|]. intros d Guard. try unfold size_guard in Guard.
  destruct (eligible _ _ _ _ Guard) as [Eq Test]. subst d. apply Next.
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. intros _.
  change (Ok (U (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s)))))
    <? U (poolIndex (poolTop (heap s)))) = Ok false) in Test.
  injection Test as Bound. apply Z.ltb_ge in Bound.
  change (PoolRoom (heap s) (poolTop (heap s)) (locals s 3)). unfold PoolRoom.
  rewrite Empty,zero_unsigned.
  pose proof (observed_length_le (tierA 0 (poolTier (poolTop (heap s)))) (heap s)). lia.
Qed.
End AguaLPendingTempListAfterFrontierOffsets.
Print Assumptions AguaLPendingTempListAfterFrontierOffsets.at_count
  AguaLPendingTempListAfterFrontierOffsets.pass_count AguaLPendingTempListAfterFrontierOffsets.start.
