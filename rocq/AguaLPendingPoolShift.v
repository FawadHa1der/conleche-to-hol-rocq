(** Both shifts use the same high-tier store frame. The left shift
    checks its two variable lengths separately before reserving one
    extra word. Successful trimming can only reduce the advance. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaSlots AguaLArenaPoolAddress AguaLFrontIdGet AguaLEnvPromoteCv
  AguaLRuntimeSequenceControl AguaLPendingScratchPool AguaLPendingPoolLoop
  AguaLPendingPoolTrim AguaLPendingPoolMul AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaSlots AguaLArenaPoolAddress AguaLFrontIdGet
  AguaLRuntimeSequenceControl AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolShift.
Local Notation P := AguaCheckerSourceProgram.
Definition saved := [1%nat;4%nat;5%nat;6%nat].
Definition total (left : bool) :=
  if left then Binary BAdd (Binary BAdd (Var 6) (Var 1)) (Const (W 1)) else Var 5.
Definition lengthOf (left : bool) s :=
  if left then add (add (locals s 6) (locals s 1)) (W 1) else locals s 5.
Definition trimCall left := Call [5%nat] "nat_trim" [Var 4;total left].
Definition leftLoop a b c := Seq a (Seq (Assign 8 (Const (W 0))) (Seq b (Seq c (trimCall true)))).
Definition rightLoop a := Seq a (trimCall false).
Definition publish :=
  Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 4) (Var 5))) (Return [Var 5]).
Definition room := Binary BSub (Len64T 0 (Var 11)) (Var 12).
Definition init branch :=
  Seq (Assign 4 (Ld64 1 (Const (W 0))))
    (Seq (Assign 11 (Binary BShr (Var 4) (Const (W 40))))
      (Seq (Assign 12 (Binary BAnd (Var 4) (Const (W 1099511627775))))
        (Seq branch publish))).
Definition amount tail :=
  Seq (Ite (Compare Eq (Var 3) (Const (W 1)))
    (Assign 6 (Ld64T 0 (Binary BShr (Var 2) (Const (W 40)))
      (Binary BAnd (Var 2) (Const (W 1099511627775))))) Skip)
    (Seq (Assign 7 (Binary BAnd (Var 6) (Const (W 63))))
      (Seq (Assign 6 (Binary BShr (Var 6) (Const (W 6)))) tail)).
Definition guard test := Ite test (Stop (Const (W 0))) Skip.
Definition leftCode a b c := init
  (Ite (Compare Ne (Var 1) (Const (W 0)))
    (Seq (guard (Compare Ult (Const (W 1)) (Var 3)))
      (amount (Seq (guard (Compare Ule room (Var 1)))
        (Seq (guard (Compare Ult (Binary BSub (Binary BSub room (Var 1)) (Const (W 1))) (Var 6)))
          (leftLoop a b c))))) Skip).
Definition rightCode a := init
  (Ite (Compare Ult (Var 3) (Const (W 2)))
    (amount (Ite (Compare Ult (Var 6) (Var 1))
      (Seq (Assign 0 (Binary BAdd (Var 0) (Var 6)))
        (Seq (Assign 5 (Binary BSub (Var 1) (Var 6)))
          (Seq (guard (Compare Ult room (Var 5)))
            (Seq (Assign 9 (Ld64T 0 (Binary BShr (Var 0) (Const (W 40)))
              (Binary BAnd (Var 0) (Const (W 1099511627775))))) (rightLoop a))))) Skip))
    (guard (Compare Ule (Const (W 144115188075855872)) (Var 1)))).
Lemma leftCodeAt : lookup P "nat_shl" = Some AguaCheckerSourceFn1114.
Proof. reflexivity. Qed.
Lemma rightCodeAt : lookup P "nat_shr" = Some AguaCheckerSourceFn1116.
Proof. reflexivity. Qed.
Lemma leftShape : exists a b c, body AguaCheckerSourceFn1114 = leftCode a b c /\
  AguaLPendingPoolLoop.compatible 11 saved (Seq (Seq (Seq a (Assign 8 (Const (W 0)))) b) c) = true.
Proof.
  cbn [body AguaCheckerSourceFn1114]. unfold leftCode,init,amount,guard,room,leftLoop,trimCall,total,publish.
  do 3 eexists. split;reflexivity.
Qed.
Lemma rightShape : exists a, body AguaCheckerSourceFn1116 = rightCode a /\
  AguaLPendingPoolLoop.compatible 11 saved a = true.
Proof.
  cbn [body AguaCheckerSourceFn1116]. unfold rightCode,init,amount,guard,room,rightLoop,trimCall,total,publish.
  eexists. split;reflexivity.
Qed.

Definition free m := sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m)).
Lemma leftRoom m n p : Upper m -> High m ->
  U n < U (free m) -> U p <= U (sub (sub (free m) n) (W 1)) ->
  U (poolIndex (poolTop m)) + U (add (add p n) (W 1)) <= capacity m.
Proof.
  intros Small Hot First Second.
  pose proof (AguaLPendingPoolMul.room m (free m) Small Hot (Z.le_refl _)) as Space.
  change (capacity m < 1099511627776) in Small.
  pose proof (pool_index_bound (poolTop m)). pose proof (U_range n). pose proof (U_range p).
  rewrite !sub_unsigned,one_unsigned in Second.
  rewrite (Z.mod_small (U (free m) - U n)) in Second by (unfold wordModulus;lia).
  rewrite Z.mod_small in Second by (unfold wordModulus;lia).
  rewrite !add_unsigned,one_unsigned.
  rewrite (Z.mod_small (U p + U n)) by (unfold wordModulus;lia).
  rewrite Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Local Opaque AguaCheckerSourceProgram exec run invoke ld64 W U add sub set64 len64 bound X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Lemma publish_keeps k s sig t :
  locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (locals s 5) <= capacity (heap s) ->
  step P (exec P k) publish s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intros Base Fits Run. unfold publish in Run. reduce_body Run.
  destruct (bound (W 0) (words (heap s) (tier0 1))); reduce_body Run; [|discriminate].
  injection Run as Signal Final. subst t. cbn [heap setHeap]. rewrite Base.
  exact (commit _ _ Fits).
Qed.
Lemma trimmed k left s sig t :
  locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf left s) <= capacity (heap s) ->
  step P (exec P k) (Seq (trimCall left) publish) s = Ok (sig,t) ->
  Keeps (heap s) (heap t).
Proof.
  intros Base Fits Run.
  assert (Size : evalE (total left) s = Ok (lengthOf left s)) by (destruct left;reflexivity).
  unfold trimCall in Run. cbn [step evalArgs evalE bind] in Run.
  rewrite Size in Run. cbn [bind] in Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;lengthOf left s] s)
    as [[vs mid]|err] eqn:Trim; cbn [bind] in Run; [|discriminate].
  destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
  apply (publish_keeps k (setLoc s 5 (hd (W 0) vs)) sig t); [exact Base| |exact Run].
  cbn [heap locals setLoc Nat.eqb]. lia.
Qed.
Lemma writeLoop k left work s sig t :
  AguaLPendingPoolLoop.compatible 11 saved work = true ->
  locals s 11 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf left s) <= capacity (heap s) ->
  step P (exec P k) (Seq work (Seq (trimCall left) publish)) s = Ok (sig,t) ->
  Keeps (heap s) (heap t).
Proof.
  intros Clean Tier Base Fits Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loop Tail]].
  destruct (AguaLPendingPoolLoop.loop k 11 saved work s out mid Loop Clean Tier)
    as (Signal & Loc & Top & Cap & Low). subst out.
  apply (chain _ (heap mid)).
  - intros Small Hot. split.
    + change (capacity (heap mid) < 1099511627776). rewrite Cap. exact Small.
    + split; [unfold High;rewrite Top,Cap;exact Hot|exact Low].
  - apply (trimmed k left mid sig t); [| |exact Tail].
    + rewrite (Loc 4%nat ltac:(unfold saved;cbn;auto)),Top. exact Base.
    + rewrite Top,Cap. unfold lengthOf.
      rewrite (Loc 6%nat ltac:(unfold saved;cbn;auto 6)),
        (Loc 1%nat ltac:(unfold saved;cbn;auto)),(Loc 5%nat ltac:(unfold saved;cbn;auto)).
      exact Fits.
Qed.
Lemma writeLeft k a b c s sig t :
  AguaLPendingPoolLoop.compatible 11 saved (Seq (Seq (Seq a (Assign 8 (Const (W 0)))) b) c) = true ->
  locals s 11 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf true s) <= capacity (heap s) ->
  step P (exec P k) (Seq (leftLoop a b c) publish) s = Ok (sig,t) ->
  Keeps (heap s) (heap t).
Proof.
  intros Clean Tier Base Fits Run. unfold leftLoop in Run.
  do 4 rewrite runtime_sequence_associate in Run.
  do 3 rewrite <- runtime_sequence_associate in Run.
  exact (writeLoop k true _ s sig t Clean Tier Base Fits Run).
Qed.
Lemma writeRight k a s sig t :
  AguaLPendingPoolLoop.compatible 11 saved a = true ->
  locals s 11 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf false s) <= capacity (heap s) ->
  step P (exec P k) (Seq (rightLoop a) publish) s = Ok (sig,t) ->
  Keeps (heap s) (heap t).
Proof.
  intros Clean Tier Base Fits Run. unfold rightLoop in Run.
  rewrite runtime_sequence_associate in Run.
  exact (writeLoop k false a s sig t Clean Tier Base Fits Run).
Qed.
Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma minus x y : evalBin BSub x y = sub x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex leftLoop rightLoop publish.
Local Ltac expand H :=
  repeat rewrite plus in H; repeat rewrite minus in H;
  repeat rewrite shifted in H; repeat rewrite masked in H.
Local Ltac begin_shift m H :=
  unfold init,amount,guard,room in H; reduce_body H;
  let Read := fresh "Read" in let base := fresh "base" in let At := fresh "At" in
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body H; [|discriminate];
  pose proof (front_id_ld64 _ _ _ _ Read) as At;
  change (poolTop m = base) in At; subst base; expand H.
Local Ltac get_amount m c d H :=
  destruct (X64Words.eqb d (W 1)); reduce_body H; expand H;
  [destruct (ld64 m (tierA 0 (poolTier c)) (poolIndex c)) as [w|err]; reduce_body H;
    [|discriminate]|]; expand H.
Local Ltac zero_case k m r last H Small Hot :=
  match type of H with
  | step _ _ publish ?s = _ =>
    let Fits := fresh "Fits" in
    assert (Fits : U (poolIndex (poolTop m)) + U (W 0) <= capacity m)
      by (rewrite zero_unsigned,Z.add_0_r; exact (proj2 Hot));
    exact (publish_keeps k s r last eq_refl Fits H Small Hot)
  end.
Local Ltac left_case k m r last H Small Hot Clean :=
  let First := fresh "First" in let Second := fresh "Second" in let Fits := fresh "Fits" in
  lazymatch type of H with
  | context[U (sub (len64 ?h ?arr) ?index) <=? U ?n] =>
    destruct (U (sub (len64 h arr) index) <=? U n) eqn:First
  end; reduce_body H; [discriminate|];
  apply Z.leb_gt in First; expand H;
  lazymatch type of H with
  | context[U (sub (sub ?sp ?n) (W 1)) <? U ?p] =>
    destruct (U (sub (sub sp n) (W 1)) <? U p) eqn:Second;
    reduce_body H; [discriminate|]; apply Z.ltb_ge in Second;
    pose proof (leftRoom m n p Small Hot First Second) as Fits
  end;
  lazymatch type of H with
  | context[step _ _ (leftLoop ?a ?b ?c) ?s] =>
    exact (writeLeft k a b c s r last Clean (proj1 Hot) eq_refl Fits H Small Hot)
  end.
Theorem shl k a b c d m vs t : run P k "nat_shl" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ leftCodeAt (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  injection Last as Eq. subst t.
  destruct leftShape as (u & v & w0 & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold leftCode in Body. begin_shift m Body.
  destruct (X64Words.eqb b (W 0)); reduce_body Body; [zero_case k m r last Body Small Hot|].
  destruct (U (W 1) <? U d); reduce_body Body; [discriminate|].
  get_amount m c d Body; left_case k m r last Body Small Hot Clean.
Qed.
Local Ltac right_case k m r last H Small Hot Clean :=
  let Space := fresh "Space" in let Fits := fresh "Fits" in
  lazymatch type of H with
  | context[U ?p <? U ?n] => destruct (U p <? U n)
  end; reduce_body H; [|zero_case k m r last H Small Hot]; expand H;
  lazymatch type of H with
  | context[U (sub (len64 ?h ?arr) ?index) <? U ?n] =>
    destruct (U (sub (len64 h arr) index) <? U n) eqn:Space; reduce_body H; [discriminate|];
    apply Z.ltb_ge in Space; pose proof (AguaLPendingPoolMul.room m n Small Hot Space) as Fits
  end; expand H;
  lazymatch type of H with
  | context[ld64 m ?arr ?off] =>
    destruct (ld64 m arr off) as [val|err]; reduce_body H; [|discriminate]
  end;
  lazymatch type of H with
  | context[step _ _ (rightLoop ?a) ?s] =>
    exact (writeRight k a s r last Clean (proj1 Hot) eq_refl Fits H Small Hot)
  end.
Theorem shr k a b c d m vs t : run P k "nat_shr" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rightCodeAt (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  injection Last as Eq. subst t.
  destruct rightShape as (u & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold rightCode in Body. begin_shift m Body.
  destruct (U d <? U (W 2)); reduce_body Body.
  - get_amount m c d Body; right_case k m r last Body Small Hot Clean.
  - destruct (U (W 144115188075855872) <=? U b); reduce_body Body; [discriminate|].
    zero_case k m r last Body Small Hot.
Qed.
End AguaLPendingPoolShift.
Print Assumptions AguaLPendingPoolShift.shl AguaLPendingPoolShift.shr.
