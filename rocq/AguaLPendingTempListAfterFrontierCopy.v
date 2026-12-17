(** A pool_copy0 store can lie below the current cursor, because the
    allocator advances that cursor before the loop. Keep the slice
    bound from just before the allocation. Neither the allocator nor
    the body of this copy loop writes any record or count. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceRows AguaLPendingSliceHandoff
  AguaLPendingSliceBypass AguaLPendingSliceWrites AguaLPendingSliceCount
  AguaLPendingTempListAfterCells AguaLPendingTempListAfterFrontier
  AguaLPendingTempListAfterFrontierInsert AguaLPendingTempListAfterFrontierMove
  AguaLPendingTempListAfterFrontierTrace AguaLPendingTempListAfterFrontierOffsets
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceRows AguaLPendingSliceHandoff
  AguaLPendingSliceCount AguaLPendingTempListAfterFrontier
  AguaLPendingTempListAfterFrontierInsert.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierCopy.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Inside := AguaLPendingTempListAfterCells.Inside.
Local Notation Covers := AguaLPendingTempListAfterCells.Covers.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke add set64.
Definition Reserved final s :=
  exists before, Good (Mark final before) (heap s) /\
    locals s 2 = alloc0Q before /\
    U (locals s 2) + U (locals s 1) < 1099511627776.
Lemma continued final : Keeps (Reserved final) copy0Body.
Proof.
  intros k s t (before & Rows & Base & Limit) Run.
  destruct (copy0_body_success _ _ _ _ _ Run) as (_ & _ & _ & Frame).
  exists before. split.
  - exact (transfer _ _ _ (standard k copy0Body s Normal t eq_refl Run) Rows).
  - rewrite (Frame 2%nat ltac:(discriminate)),(Frame 1%nat ltac:(discriminate)).
    exact (conj Base Limit).
Qed.
Definition Clear final j s := forall x i o n, evalE j s = Ok x ->
  Pick (heap s) Ls i o n -> Pick final Ls i o n ->
  Inside o n -> Covers o n x -> False.
Lemma separate final s :
  Reserved final s -> evalC (Compare Ult (Var 3) (Var 1)) s = Ok true ->
  Clear final (Binary BAdd (Var 2) (Var 3)) s.
Proof.
  intros (before & Rows & Base & Limit) Test x i o n At Here End Room Hit.
  change (Ok (U (locals s 3) <? U (locals s 1)) = Ok true) in Test.
  change (Ok (add (locals s 2) (locals s 3)) = Ok x) in At.
  injection Test as Bound. apply Z.ltb_lt in Bound. injection At as Address. subst x.
  pose proof (AguaLPendingTempListAfterFrontierOffsets.offset (locals s 2) (locals s 3)
    ltac:(lia)) as Lower.
  unfold AguaLPendingTempListAfterCells.Covers in Hit.
  assert (Live : n <> W 0) by (intro Eq;rewrite Eq,zero_unsigned in Hit;lia).
  pose proof (Rows _ _ _ _ Here eq_refl End Room Live) as Upper. rewrite <- Base in Upper. lia.
Qed.
Fixpoint Scope final k c s {struct c} : Prop := match c with
  | Seq a b => Scope final k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Scope final k b t
  | Ite _ a b => Scope final k a s /\ Scope final k b s
  | While test a => Reserved final s /\ Keeps (Reserved final) a /\
      forall n u, Reserved final u -> evalC test u = Ok true -> Scope final n a u
  | St64T _ _ j _ => Clear final j s
  | _ => True
  end.
Lemma copy final k s :
  PoolSmall (heap s) -> Valid final (heap s) -> Scope final k poolCopy0Body s.
Proof.
  intros Small [_ Rows]. split;[exact I|]. intros t Run.
  cbn [step evalArgs evalE bind] in Run.
  destruct (invoke P (exec P (Nat.pred k)) "pool_alloc0" [locals s 1] s)
    as [[vs u]|err] eqn:Call;cbn [bind] in Run;[|discriminate].
  injection Run as E. subst t.
  assert (Code : lookup P "pool_alloc0" = Some exactPoolAlloc0).
  { rewrite pool_alloc0_literal. exact AguaLPendingSliceBypass.allocCode. }
  destruct (pool_alloc0_success _ _ _ _ _ _ _ Code Call) as [Loc Facts].
  destruct (pool_alloc0_geometry _ _ _ _ Small Facts) as (_ & Sum & _ & Limit).
  pose proof (AguaLPendingTempListAfterFrontierMove.rows _ _ _ _ _ _ _ Code
    AguaLPendingTempListAfterFrontierMove.alloc_simple Call) as Same.
  rewrite (alloc0_returned _ _ _ _ Facts).
  split;[|intros;exact I]. split.
  - exists (heap s). split;[exact (transfer _ _ _ Same Rows)|].
    split;[reflexivity|]. change (U (alloc0Q (heap s)) + U (locals u 1) < 1099511627776).
    rewrite Loc,<- Sum. exact Limit.
  - split;[exact (continued final)|]. intros n v Start Test.
    split;[exact (separate _ _ Start Test)|intros;exact I].
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Variable final : mem.
Variable Insert : Publishes input pins final.
Local Notation At := (site abiFuelM (loaded input pins)).
Theorem reached owner k c s :
  At owner k c s -> owner = "pool_copy0" -> Scope final k c s.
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
  - destruct (IH Pick) as (Start & Keep & Body). exact (Body (Datatypes.S k) s Start Test).
  - destruct (IH Pick) as (Start & Keep & Body).
    exact (conj (Keep k s mid Start Prefix) (conj Keep Body)).
  - subst name.
    pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Parent Args Lookup) as Entry.
    pose proof (AguaLPendingTempListAfterFrontierTrace.reached input pins final Insert _ _ _ _
      Entry eq_refl) as Good.
    rewrite AguaLPendingSliceBypass.copyCode in Lookup. rewrite <- pool_copy0_literal in Lookup.
    injection Lookup as Eq. subst fd.
    exact (copy final k (State (heap s) (localsInit values))
      (AguaLPendingSliceWrites.small input pins _ _ _ _ Parent) Good).
Qed.
End Actual.
End AguaLPendingTempListAfterFrontierCopy.
Print Assumptions AguaLPendingTempListAfterFrontierCopy.continued
  AguaLPendingTempListAfterFrontierCopy.separate AguaLPendingTempListAfterFrontierCopy.reached.
