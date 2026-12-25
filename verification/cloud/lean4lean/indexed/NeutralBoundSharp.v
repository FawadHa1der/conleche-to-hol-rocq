(** A size 41 power graph followed by one assumption and a last
    call to it realizes the first possible policy switch with a
    neutral result. Both declarations and query check at fuel two. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomSelf BottomView PrefixMatchAlias SeedTower ComposeData
  ArrowMachine PickTable NeutralRead NeutralCost NeutralBound NeutralBatch.
From Joint Require NeutralRun NeutralBoundPeak ComposeImage ComposeOpt ComposeSwitch NeutralRaw PickRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma criterion ns a env xs w g t d i r :
  accept ns a env=Some xs -> below (length xs) w -> program g (body t) ->
  plan (costs xs) w=(d,i::r) ->
  (ComposeSwitch.switches env g (calls ns w (body t)) <->
   normal_whnf_rounds<=d /\ d<eager_whnf_rounds).
Proof.
  intros read small pg route.
  assert (all:forall mode f y,
    (whnf_method (checker_mode mode (S f) env []) g (calls ns w (body t))=Accept y <->
      ComposeImage.need (S d)<=f /\ d<whnf_round_limit mode /\ y=calls ns (i::r) (body t))).
  { intros mode f y. rewrite (@NeutralRun.method ns a env xs w d _ mode [] g _ f read small route pg).
    cbn [NeutralRun.result_at].
    destruct (Nat.leb_spec (ComposeImage.need (S d)) f),(Nat.ltb_spec d (whnf_round_limit mode));
      cbn [andb];split;try discriminate;try (intros [le [lt ->]];try lia;reflexivity).
    intro yes. injection yes as <-. auto. }
  assert (some:forall mode,
    (exists y,ComposeImage.returns mode env [] g (calls ns w (body t)) y) <-> d<whnf_round_limit mode).
  { intro mode. split.
    - intros [y [[|f] ok]];[discriminate|]. now apply all in ok as [_ [lt _]].
    - intro fits. exists (calls ns (i::r) (body t)),(S (ComposeImage.need (S d))).
      apply all. auto. }
  unfold ComposeSwitch.switches.
  assert (normal:(exists f y,whnf f env [] g (calls ns w (body t))=Accept y) <->
    exists y,ComposeImage.returns NormalReduction env [] g (calls ns w (body t)) y).
  { split;[intros [[|f] [y ok]];[discriminate|exists y,(S f)]|intros [y [[|f] ok]];[discriminate|exists (S f),y]];
      unfold whnf in *;rewrite PickRun.supported in *;assumption. }
  rewrite normal,!some,Nat.le_ngt. reflexivity.
Qed.

Theorem minimum ns a env xs w g t d r :
  accept ns a env=Some xs -> below (length xs) w -> program g (body t) ->
  plan (costs xs) w=(d,r) -> r<>[] ->
  ComposeSwitch.switches env g (calls ns w (body t)) -> 43<=budget xs w.
Proof.
  intros read vis pg route ne sw. destruct r as [|i r];[contradiction|].
  destruct (proj1 (@criterion ns a env xs w g t d i r read vis pg route) sw) as [le _].
  apply Nat.nlt_ge. intro too_small.
  pose proof (@NeutralBoundPeak.stopped xs w d (i::r) 40 route ne ltac:(lia)) as bound.
  exact (proj1 (Nat.le_ngt _ _) le (Nat.le_lt_trans _ _ _ bound ComposeOpt.forty)).
Qed.

Definition ns:=map index (seq 0 10).
Definition a:=D (leaf 0).
Definition t:=ident (leaf 0).
Definition xs:rows:=[None;Some [7;7;7;7];Some [6;6;6;6];Some [5;5;5;5];
  Some [4;4;4;4];Some [3;3;3;3];Some [2;2;2];Some [1;1;1];Some [0;0];Some []].
Definition w:word:=[8;8;8;8;9].
Definition env:=install ns a [] [] xs.
Definition query:=calls ns w (body t).
Definition reqs:=requests ns a [] xs.
Definition d:=fst (plan (costs xs) w).

Example public :
  budget xs w=43 /\ accept ns a env=Some xs /\
  NeutralRaw.run 2 [] a [] reqs=Some env /\
  check_declarations 2 [] reqs=Accept env /\
  check 2 env [] empty_context query (paint a)=Accept tt.
Proof. vm_compute. repeat split. Qed.

Lemma route : plan (costs xs) w=(d,[9]).
Proof. unfold d. destruct (plan (costs xs) w) as [n r] eqn:step.
  assert (last:snd (plan (costs xs) w)=[9]) by (vm_compute;reflexivity).
  rewrite step in last. cbn [snd] in last. now subst r.
Qed.
Lemma peak : d=ComposeOpt.peak 41.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Theorem switch : ComposeSwitch.switches env empty_context query /\
  whnf_method (checker_mode EagerReduction 3 env []) empty_context query=
    Accept (calls ns [9] (body t)).
Proof.
  pose proof (proj1 (proj2 public)) as read.
  assert (vis:below (length xs) w) by (vm_compute;repeat constructor).
  pose proof (ComposeSwitch.local_identity empty_context (leaf 0)) as pg.
  pose proof ComposeOpt.crossing as fits. rewrite <-peak in fits.
  split.
  - exact (proj2 (@criterion ns a env xs w empty_context t d 9 [] read vis pg route) fits).
  - unfold query,t. rewrite (@NeutralRun.method ns a env xs w d _ EagerReduction [] empty_context _ 2
       read vis route pg).
    cbn [NeutralRun.result_at whnf_round_limit].
    assert (fee:forall k,ComposeImage.need (S k)<=2) by (intros [|k];cbn [ComposeImage.need];lia).
    rewrite (proj2 (Nat.leb_le _ _) (fee d)),(proj2 (Nat.ltb_lt _ _) (proj2 fits)). reflexivity.
Qed.

Print Assumptions criterion.
Print Assumptions minimum.
Print Assumptions public.
Print Assumptions route.
Print Assumptions peak.
Print Assumptions switch.
