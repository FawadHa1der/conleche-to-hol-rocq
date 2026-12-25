(** When does a binary singleton which exposes its argument first
    distinguish the normal and eager round limits? The ambient table
    need not use a common domain or even the forwarding grammar. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomView PrefixMatchAlias SeedTower ComposeData.
From Joint Require ComposeImage ComposeSwitch PolicyImage PolicyTrace BottomRawInfer.
From Front Require Import HeadScan HeadStep HeadDecide.
From Bridge Require Chronology Double Rigid Release.
From Count Require Spectrum Limits.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Theorem image mode env w ds ps g x y :
  decide env w=Some (ds,[]) -> program g x ->
  (ComposeImage.returns mode env ps g (wrap w x) y <->
   length ds<whnf_round_limit mode /\ PolicyImage.image x y).
Proof.
  intros route pg. split.
  - intros [[|f] yes];[discriminate|].
    rewrite (@Release.method mode env ps g x pg w ds route f) in yes.
    unfold ComposeImage.answer in yes. destruct (_ && _) eqn:gate;[|discriminate].
    apply andb_true_iff in gate as [_ room]. split;[now apply Nat.ltb_lt|exact (PolicyImage.sound pg yes)].
  - intros [room [path normal]]. destruct (count_path path) as [n steps].
    exists (S (n+2)). rewrite (@Release.method mode env ps g x pg w ds route _).
    assert (enough:ComposeImage.need (length ds)<=n+2)
      by (destruct (length ds) as [|[|d]];cbn [ComposeImage.need];lia).
    unfold ComposeImage.answer. rewrite (proj2 (Nat.leb_le _ _) enough),(proj2 (Nat.ltb_lt _ _) room).
    apply (core_complete _ _ pg steps normal). destruct (length ds);lia.
Qed.

Theorem difference env w ds g t : decide env w=Some (ds,[]) -> program g (body t) ->
  (ComposeSwitch.switches env g (wrap w (body t)) <->
    normal_whnf_rounds<=length ds /\ length ds<eager_whnf_rounds /\ wh_halts (forget t)).
Proof.
  intros route pg. unfold ComposeSwitch.switches.
  rewrite (@Release.halts env w ds [] g _ _ route pg (BottomRawInfer.support env t)).
  assert (eq:(exists y,ComposeImage.returns EagerReduction env [] g (wrap w (body t)) y) <->
      length ds<eager_whnf_rounds /\ wh_halts (forget t)).
  { rewrite <-(@PolicyTrace.reaches BottomWorld.bottom t).
    split.
    - intros [y hit]. apply (@image _ _ _ _ _ _ _ y route pg) in hit. split;[exact (proj1 hit)|].
      exists y. exact (proj2 hit).
    - intros [lt [y hit]]. exists y. apply (@image _ _ _ _ _ _ _ y route pg). auto. }
  rewrite eq,Nat.le_ngt. tauto.
Qed.

Lemma small env x ds r : Chronology.ordered env -> Double.arity env 2 ->
  decide env [x]=Some (ds,r) -> length env<=16 -> length ds<normal_whnf_rounds.
Proof.
  intros ord fan hit size. pose proof (@Double.binary env x ds r ord fan hit) as price.
  assert (upper:(2^N.of_nat (length env)<=2^16)%N) by (apply N.pow_le_mono_r;lia).
  change (2^16)%N with 65536%N in upper. pose proof Limits.normal_cost. lia.
Qed.

Lemma normal : 3*2^15<=normal_whnf_rounds /\ normal_whnf_rounds<4*2^15.
Proof.
  pose proof Limits.normal_cost as eq.
  assert (bounds:(N.of_nat (3*2^15)<=100000<N.of_nat (4*2^15))%N).
  { rewrite !Nat2N.inj_mul,!Nat2N.inj_pow. vm_compute. split;[discriminate|reflexivity]. }
  lia.
Qed.
Lemma eager : 3*2^18<=eager_whnf_rounds /\ eager_whnf_rounds<4*2^18.
Proof.
  pose proof Limits.eager_cost as eq.
  assert (bounds:(N.of_nat (3*2^18)<=1000000<N.of_nat (4*2^18))%N).
  { rewrite !Nat2N.inj_mul,!Nat2N.inj_pow. vm_compute. split;[discriminate|reflexivity]. }
  lia.
Qed.

Theorem first f rs env x ds g t :
  check_declarations f [] rs=Accept env -> length env=17 ->
  Double.arity env 2 -> decide env [x]=Some (ds,[]) -> program g (body t) ->
  (ComposeSwitch.switches env g (wrap [x] (body t)) <->
   Rigid.ladder_at env 2 16 x /\ wh_halts (forget t)).
Proof.
  intros ok size fan hit pg. rewrite (@difference _ _ _ _ _ hit pg).
  rewrite (@Spectrum.cutoff f rs env 15 x ds [] normal_whnf_rounds ok size fan hit
    (proj1 normal) (proj2 normal)).
  pose proof (@Double.binary env x ds [] (@Chronology.chronological f rs env ok) fan hit) as price.
  rewrite size in price. change (2^N.of_nat 17)%N with 131072%N in price.
  pose proof Limits.eager_cost. assert (length ds<eager_whnf_rounds) by lia. tauto.
Qed.

Theorem first_eager f rs env x ds r :
  check_declarations f [] rs=Accept env -> length env=20 ->
  Double.arity env 2 -> decide env [x]=Some (ds,r) ->
  (eager_whnf_rounds<=length ds <-> Rigid.ladder_at env 2 19 x /\ r=[]).
Proof.
  intros ok size fan hit. exact (@Spectrum.cutoff f rs env 18 x ds r eager_whnf_rounds
    ok size fan hit (proj1 eager) (proj2 eager)).
Qed.

Print Assumptions image.
Print Assumptions difference.
Print Assumptions small.
Print Assumptions normal.
Print Assumptions eager.
Print Assumptions first.
Print Assumptions first_eager.
