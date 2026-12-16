(** The five binary limb loops preserve the saved cursor and requested
    width. Their guard checks free room before any store. Addition needs
    one further word for carry. A borrowing subtraction commits zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaPool AguaLFrontIdGet AguaLEnvPromoteCv AguaLRuntimeSequenceControl
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingPoolTrim AguaLPendingPoolMul
  AguaCheckerSourceProgram AguaCheckerSourcePart032 AguaCheckerSourcePart033
  AguaCheckerSourcePart034 AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaPool AguaLFrontIdGet AguaLRuntimeSequenceControl AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolAdd.
Local Notation P := AguaCheckerSourceProgram.

Inductive mode := Sum | Difference | Logic.
Definition register op := match op with Logic => 9%nat | _ => 10%nat end.
Definition guardCmp op := match op with Sum => Ule | _ => Ult end.
Definition width op n := match op with Sum => add n (W 1) | _ => n end.
Definition carry := St64T 0 (Var 10) (Binary BAdd (Var 11) (Var 5)) (Var 7).
Definition written op work := match op with Sum => Seq work carry | _ => work end.
Definition publish :=
  Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 4) (Var 5))) (Return [Var 5]).
Definition finish op :=
  match op with
  | Sum => Seq (Call [5%nat] "nat_trim" [Var 4;Binary BAdd (Var 5) (Const (W 1))]) publish
  | Difference =>
    Seq (Ite (Compare Ne (Var 7) (Const (W 0))) (Assign 5 (Const (W 0)))
      (Call [5%nat] "nat_trim" [Var 4;Var 5])) publish
  | Logic => AguaLPendingPoolMul.finish
  end.
Definition calculate op work :=
  match op with
  | Sum => Seq work (Seq carry (finish Sum))
  | _ => Seq work (finish op)
  end.
Definition check op work :=
  Seq (Ite (Compare (guardCmp op)
    (Binary BSub (Len64T 0 (Var (register op))) (Var (Datatypes.S (register op)))) (Var 5))
    (Stop (Const (W 0))) Skip) (calculate op work).
Definition reserve op test work :=
  Seq (Assign 4 (Ld64 1 (Const (W 0))))
  (Seq (Assign (register op) (Binary BShr (Var 4) (Const (W 40))))
  (Seq (Assign (Datatypes.S (register op)) (Binary BAnd (Var 4) (Const (W 1099511627775))))
  (Seq (Assign 5 (Var 1))
  (Seq (Ite test (Assign 5 (Var 3)) Skip) (check op work))))).
Definition Shape op name :=
  exists fd test work, lookup P name = Some fd /\ body fd = reserve op test work /\
    AguaLPendingPoolLoop.compatible (register op) [4%nat;5%nat] (written op work) = true.

Local Ltac shape fd :=
  exists fd; do 2 eexists; split; [reflexivity|];
  split; reflexivity.
Lemma addition : Shape Sum "nat_add".
Proof. shape AguaCheckerSourceFn1054. Qed.
Lemma subtraction : Shape Difference "nat_sub".
Proof. shape AguaCheckerSourceFn1118. Qed.
Lemma conjunction : Shape Logic "nat_land".
Proof. shape AguaCheckerSourceFn1080. Qed.
Lemma disjunction : Shape Logic "nat_lor".
Proof. shape AguaCheckerSourceFn1085. Qed.
Lemma exclusive : Shape Logic "nat_xor".
Proof. shape AguaCheckerSourceFn1124. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 len64 bound X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma fit op m n : Upper m -> High m ->
  evalCmp (guardCmp op)
    (evalBin BSub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) n = false ->
  U (poolIndex (poolTop m)) + U (width op n) <= capacity m.
Proof.
  intros Small Hot Guard. apply (AguaLPendingPoolMul.room _ _ Small Hot).
  set (free := sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))).
  change (U (width op n) <= U free).
  change (evalCmp (guardCmp op) free n = false) in Guard.
  destruct op; cbn [guardCmp evalCmp width] in Guard |- *.
  - apply Z.leb_gt in Guard. pose proof (U_range free). pose proof (U_range n).
    rewrite add_unsigned,one_unsigned,Z.mod_small; lia.
  - exact (proj1 (Z.ltb_ge _ _) Guard).
  - exact (proj1 (Z.ltb_ge _ _) Guard).
Qed.

Lemma finish_keeps op k s sig t :
  locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (width op (locals s 5)) <= capacity (heap s) ->
  step P (exec P k) (finish op) s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intros Base Fits Run. destruct op.
  - cbn [width] in Fits. unfold finish,publish in Run. reduce_body Run.
    destruct (invoke P (exec P k) "nat_trim" [locals s 4;evalBin BAdd (locals s 5) (W 1)] s)
      as [[vs mid]|err] eqn:Trim; reduce_body Run; [|discriminate].
    destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
    change (U (hd (W 0) vs) <= U (add (locals s 5) (W 1))) in Short.
    destruct (bound (W 0) (words (heap s) (tier0 1))); reduce_body Run; [|discriminate].
    injection Run as Signal Done. subst t. cbn [heap setHeap setLoc]. rewrite Base.
    apply (commit (heap s) (hd (W 0) vs)). lia.
  - cbn [width] in Fits. unfold finish,publish in Run. reduce_body Run.
    destruct (X64Words.eqb (locals s 7) (W 0)); reduce_body Run.
    + apply (AguaLPendingPoolMul.finish_keeps k s sig t Base Fits).
      unfold AguaLPendingPoolMul.finish. exact Run.
    + destruct (bound (W 0) (words (heap s) (tier0 1))); reduce_body Run; [|discriminate].
      injection Run as Signal Done. subst t. cbn [heap setHeap setLoc]. rewrite Base.
      apply (commit (heap s) (W 0)). rewrite zero_unsigned. pose proof (U_range (locals s 5)). lia.
  - exact (AguaLPendingPoolMul.finish_keeps k s sig t Base Fits Run).
Qed.

Lemma parts op work k s :
  step P (exec P k) (calculate op work) s =
    step P (exec P k) (Seq (written op work) (finish op)) s.
Proof.
  destruct op; [symmetry; apply runtime_sequence_associate|reflexivity|reflexivity].
Qed.

Lemma calculate_keeps op work k s sig t :
  AguaLPendingPoolLoop.compatible (register op) [4%nat;5%nat] (written op work) = true ->
  locals s (register op) = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (width op (locals s 5)) <= capacity (heap s) ->
  step P (exec P k) (calculate op work) s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intros Clean Tier Base Fits Run. rewrite parts in Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loop Tail]].
  destruct (AguaLPendingPoolLoop.loop k (register op) [4%nat;5%nat] (written op work)
    s out mid Loop Clean Tier) as (Signal & Loc & Top & Cap & Low). subst out.
  apply (chain _ (heap mid)).
  - intros Small Hot. split.
    + change (capacity (heap mid) < 1099511627776). rewrite Cap. exact Small.
    + split; [unfold High;rewrite Top,Cap;exact Hot|exact Low].
  - apply (finish_keeps op k mid sig t); [| |exact Tail].
    + rewrite (Loc 4%nat (or_intror (or_introl eq_refl))),Top. exact Base.
    + rewrite (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))),Top,Cap. exact Fits.
Qed.

Local Opaque calculate.
Lemma checked op work k s sig t :
  AguaLPendingPoolLoop.compatible (register op) [4%nat;5%nat] (written op work) = true ->
  locals s 4 = poolTop (heap s) ->
  locals s (register op) = poolTier (poolTop (heap s)) ->
  locals s (Datatypes.S (register op)) = poolIndex (poolTop (heap s)) ->
  step P (exec P k) (check op work) s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intros Clean Base Tier Index Run Small Hot. unfold check in Run.
  cbn [step evalC evalE bind] in Run. rewrite Tier,Index in Run.
  destruct (evalCmp (guardCmp op)
    (evalBin BSub (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s)))))
      (poolIndex (poolTop (heap s)))) (locals s 5)) eqn:Guard;
    cbn [step evalE bind] in Run; [discriminate|].
  exact (calculate_keeps op work k s sig t Clean (eq_trans Tier (proj1 Hot)) Base
    (fit _ _ _ Small Hot Guard) Run Small Hot).
Qed.

Local Opaque check.
Lemma binary op name k a b c d m vs t : Shape op name ->
  run P k name [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof.
  intros (fd & test & work & Code & Layout & Clean) Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  injection Last as Eq. subst t. rewrite Layout,exec_unroll in Body.
  unfold reserve in Body. destruct op; cbn [register] in Body; reduce_body Body.
  all: destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  all: pose proof (front_id_ld64 _ _ _ _ Read) as Top; change (poolTop m = base) in Top; subst base.
  all: lazymatch type of Body with
  | context [evalC ?cond ?st] =>
    destruct (evalC cond st) as [[|]|err]; reduce_body Body; [| |discriminate]
  end.
  all: lazymatch type of Body with
  | step _ _ (check ?kind ?task) ?st = _ =>
    exact (checked kind task k st sig last Clean eq_refl eq_refl eq_refl Body)
  end.
Qed.

Theorem nat_add k a b c d m vs t :
  run P k "nat_add" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof. exact (binary _ _ _ _ _ _ _ _ _ _ addition). Qed.
Theorem nat_sub k a b c d m vs t :
  run P k "nat_sub" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof. exact (binary _ _ _ _ _ _ _ _ _ _ subtraction). Qed.
Theorem nat_land k a b c d m vs t :
  run P k "nat_land" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof. exact (binary _ _ _ _ _ _ _ _ _ _ conjunction). Qed.
Theorem nat_lor k a b c d m vs t :
  run P k "nat_lor" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof. exact (binary _ _ _ _ _ _ _ _ _ _ disjunction). Qed.
Theorem nat_xor k a b c d m vs t :
  run P k "nat_xor" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof. exact (binary _ _ _ _ _ _ _ _ _ _ exclusive). Qed.

End AguaLPendingPoolAdd.
Print Assumptions AguaLPendingPoolAdd.nat_add AguaLPendingPoolAdd.nat_sub
  AguaLPendingPoolAdd.nat_land AguaLPendingPoolAdd.nat_lor AguaLPendingPoolAdd.nat_xor.
