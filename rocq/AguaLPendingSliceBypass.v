(** The four promotion wrappers have a real test on the high bits.
    On the taken branch, use the guard on the actual pool_alloc0 inside
    pool_copy0. No pool cursor invariant, copy correctness, successful
    outer return, or declaration typing premise is used. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0
  AguaLArenaSlots AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap
  AguaLPendingWorkerLoaded AguaLPendingSliceHandoff
  AguaCheckerSourceProgram AguaCheckerSourcePart025 AguaCheckerSourcePart041 AguaCheckerTable.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0
  AguaLArenaSlots AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap
  AguaLPendingWorkerLoaded AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceBypass.
Local Notation P := AguaCheckerSourceProgram.
Definition prepare loc := Ite
  (Compare AguaL.Ne (Binary BShr (Var loc) (Const (W 40))) (Const (W 0)))
  (Call [loc] "pool_copy0" [Var loc;Var (Datatypes.S loc)]) Skip.
Definition bracket loc out name args := Seq (prepare loc)
  (Seq (Assign out (Ld64 1 (Const (W 1))))
    (Seq (St64 1 (Const (W 1)) (Const (W 0)))
      (Seq (Call [Datatypes.S out] name args)
        (Seq (St64 1 (Const (W 1)) (Var out)) (Return [Var (Datatypes.S out)]))))).
Definition two name := FunDecl 2 4 (bracket 0 2 name [Var 0;Var 1]).
Definition three := FunDecl 3 5 (bracket 1 3 "intern_nstr" [Var 0;Var 1;Var 2]).
Lemma piL : lookup P "pi_lit" = Some (two "intern_lit").
Proof. reflexivity. Qed.
Lemma piS : lookup P "pi_lit_str" = Some (two "intern_lit_str").
Proof. reflexivity. Qed.
Lemma piU : lookup P "pi_ls" = Some (two "intern_ls").
Proof. reflexivity. Qed.
Lemma piN : lookup P "pi_nstr" = Some three.
Proof. reflexivity. Qed.
Lemma reserve : lookup P "intern_reserved_pins" = Some AguaCheckerSourceFn0830.
Proof. reflexivity. Qed.
Lemma copyCode : lookup P "pool_copy0" = Some AguaCheckerSourceFn1314.
Proof. reflexivity. Qed.
Lemma allocCode : lookup P "pool_alloc0" = Some AguaCheckerSourceFn1312.
Proof. reflexivity. Qed.
Lemma size_low : abiSizeZ checkerTable (tier0 0) = 4294967296.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiWords abiSz Nat.pow invoke exec.
Lemma initial input pins : PoolSmall (loaded input pins).
Proof.
  split; [|exact (AguaLPendingWorkerLoaded.initial input pins)].
  change (Z.of_nat (List.length (repeat (W 0) (abiSz checkerTable (tier0 0)))) < 1099511627776).
  rewrite repeat_length, <- abi_size_binary, size_low. reflexivity.
Qed.
Lemma sizes k c s t : PoolSmall (heap s) -> step P (exec P k) c s = Ok (Normal,t) ->
  PoolSmall (heap t).
Proof.
  intros Small Run.
  pose proof (proj2 (post_sizes (@fsound_stepExec P k c s AguaLBce.empty Normal t
    Run (holds_empty s)))) as Equal.
  unfold PoolSmall. rewrite !Equal. exact Small.
Qed.
Lemma copied k s src n wordsOut t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "pool_copy0" [src;n] s = Ok (wordsOut,t) ->
  poolTier (hd (W 0) wordsOut) = W 0.
Proof.
  intros Small Run.
  destruct (pool_copy0_literal_success P k s src n wordsOut t copyCode allocCode Run)
    as (_ & Facts & Returned & _).
  destruct (pool_alloc0_geometry _ _ _ _ Small Facts) as (_ & _ & Low & _).
  rewrite Returned. cbn [hd]. apply U_injective.
  rewrite pool_tier_unsigned,zero_unsigned. apply Z.div_small.
  split; [exact (proj1 (U_range _))|exact Low].
Qed.
Local Opaque poolTier X64Words.eqb ld64 bound set64.
Lemma prepared k loc s t :
  PoolSmall (heap s) -> step P (exec P k) (prepare loc) s = Ok (Normal,t) ->
  poolTier (locals t loc) = W 0.
Proof.
  intros Small Run. cbn [prepare step evalC evalCmp evalE evalArgs bind] in Run.
  change (evalBin BShr (locals s loc) (W 40)) with (poolTier (locals s loc)) in Run.
  destruct (X64Words.eqb (poolTier (locals s loc)) (W 0)) eqn:Low;
    cbn [negb bind step evalE evalArgs] in Run.
  - injection Run as Eq. subst t. apply X64Words.eqb_spec. exact Low.
  - destruct (invoke P (exec P k) "pool_copy0" [locals s loc;locals s (Datatypes.S loc)] s)
      as [[vs mid]|err] eqn:Copy;cbn [bind] in Run; [|discriminate].
    injection Run as Eq. subst t. cbn [setLocs setLoc locals]. rewrite Nat.eqb_refl.
    exact (copied _ _ _ _ _ _ Small Copy).
Qed.

(** Path-local verification. At Seq only a normal completed prefix can
    reach the suffix. A loop is unsupported here, never silently skipped. *)
Definition interner name := String.eqb name "intern_lit" || String.eqb name "intern_lit_str"
  || String.eqb name "intern_ls" || String.eqb name "intern_nstr".
Definition offset (args : list word) :=
  match args with [o;_] => o | [_;o;_] => o | _ => W 0 end.
Fixpoint Safe k c s {struct c} : Prop :=
  match c with
  | Seq a b => Safe k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Safe k b t
  | Ite _ a b => Safe k a s /\ Safe k b s
  | While _ _ => False
  | Call _ f args => if interner f then
      forall vs, evalArgs args s = Ok vs -> poolTier (offset vs) = W 0 else True
  | _ => True
  end.
Lemma save k s t out loc :
  loc <> out -> step P (exec P k) (Assign out (Ld64 1 (Const (W 1)))) s = Ok (Normal,t) ->
  locals t loc = locals s loc.
Proof.
  intros Apart Run. cbn [step evalE bind] in Run.
  destruct (ld64 (heap s) (tier0 1) (W 1));cbn [bind] in Run; [|discriminate].
  injection Run as Eq. subst t. cbn [setLoc locals].
  rewrite (proj2 (Nat.eqb_neq loc out) Apart). reflexivity.
Qed.
Lemma clear k s t loc :
  step P (exec P k) (St64 1 (Const (W 1)) (Const (W 0))) s = Ok (Normal,t) ->
  locals t loc = locals s loc.
Proof.
  intro Run. cbn [step evalE bind] in Run.
  destruct (bound (W 1) (words (heap s) (tier0 1))); [|discriminate].
  injection Run as Eq. subst t. reflexivity.
Qed.
Lemma inside k loc out name es s :
  PoolSmall (heap s) -> loc <> out ->
  (forall a values, evalArgs es a = Ok values -> offset values = locals a loc) ->
  Safe k (bracket loc out name es) s.
Proof.
  intros Small Apart Observe. unfold bracket. split.
  - unfold prepare. split;exact I.
  - intros a Prep. split; [exact I|]. intros b Saved. split; [exact I|].
    intros d Cleared. split.
    + cbn [Safe]. destruct (interner name); [|exact I].
      intros vs Args. rewrite (Observe d vs Args),(clear _ _ _ loc Cleared),
        (save _ _ _ _ _ Apart Saved). exact (prepared _ loc _ _ Small Prep).
    + intros t _. split; [exact I|]. intros u _. exact I.
Qed.
Lemma pair_safe name k s : PoolSmall (heap s) -> Safe k (body (two name)) s.
Proof.
  intro Small. apply (inside k 0 2 name [Var 0;Var 1] s Small ltac:(discriminate)).
  intros a values Args. cbn [evalArgs evalE bind] in Args. injection Args as Eq.
  subst values. reflexivity.
Qed.
Lemma name_safe k s : PoolSmall (heap s) -> Safe k (body three) s.
Proof.
  intro Small.
  apply (inside k 1 3 "intern_nstr" [Var 0;Var 1;Var 2] s Small ltac:(discriminate)).
  intros a values Args. cbn [evalArgs evalE bind] in Args. injection Args as Eq.
  subst values. reflexivity.
Qed.
Lemma reserved_safe k s : Safe k (body AguaCheckerSourceFn0830) s.
Proof.
  cbn [body AguaCheckerSourceFn0830 Safe interner].
  repeat first [exact I | split | intro].
  match goal with
  | H : evalArgs _ _ = Ok ?vs |- _ =>
      cbn [evalArgs evalE bind] in H;injection H as Eq;subst vs;exact pool_zero_tier
  | H : Ok [W 0;W 0] = Ok ?vs |- _ =>
      injection H as Eq;subst vs;exact pool_zero_tier
  end.
Qed.
End AguaLPendingSliceBypass.
Print Assumptions AguaLPendingSliceBypass.initial AguaLPendingSliceBypass.sizes
  AguaLPendingSliceBypass.copied AguaLPendingSliceBypass.pair_safe
  AguaLPendingSliceBypass.name_safe AguaLPendingSliceBypass.reserved_safe.
