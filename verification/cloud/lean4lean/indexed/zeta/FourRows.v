(** At width four at least two intermediate prices must lie strictly
    between the normal limit and the predecessor of the eager limit.
    The arithmetic obstruction depends on missing prices below the
    first target, in addition to the seven-slot budget above it. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import WhnfPolicy EagerPolicy.
From Joint Require Import ComposeData.
From Count Require Limits.
From Slots Require Import Implement.
From Forty Require Import Slice.
From Forty Require Gap JointPrice Hole Distinct.
From Zeta Require Import Rows.
From Zeta Require Enumerate JointTest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Theorem project gs a k : valid gs -> Enumerate.wide k gs ->
  exists ys,valid ys /\ expense ys=bill gs a /\
    scores ys=low a (scores gs) /\ Enumerate.wide k ys.
Proof.
  intros ok width. induction width as [|w gs lim old ih].
  - exists []. split;[exact I|]. split;[reflexivity|]. split;constructor.
  - destruct ok as [vis good]. destruct (ih good) as (ys & ready & cost & ss & prior).
    cbn [bill scores]. unfold low in *. rewrite filter_app.
    cbn [filter]. destruct (Nat.leb_spec (S (pay (scores gs) w)) a) as [le|gt].
    + rewrite <-scores_length in vis.
      destruct (@rewrite_word a _ _ vis ltac:(lia)) as (v & cap & len & found).
      unfold low in cap,found. rewrite <-ss,scores_length in cap.
      exists (v::ys). split;[now split|]. split.
      * change (length v+expense ys=bill gs a+length w). lia.
      * split;[cbn [scores];now rewrite ss,found|constructor;[lia|assumption]].
    + exists ys. split;[assumption|]. now rewrite app_nil_r,Nat.add_0_r.
Qed.

(** A production of p in the price band (q,p] charges its entire
    word to the difference of the two bills. *)
Lemma producer gs k p : Enumerate.wide k gs -> In p (scores gs) ->
  exists ss w,incl ss (scores gs) /\ length w<=k /\ p=S (pay ss w) /\
    forall q,q<p -> bill gs q + length w<=bill gs p.
Proof.
  induction 1 as [|u gs lim old ih];[contradiction|].
  cbn [scores bill]. intro hit. apply in_app_iff in hit as [hit|[eq|[]]].
  - destruct (ih hit) as (ss & w & inc & width & val & cost).
    exists ss,w. split;[intros x mem;apply in_or_app;left;now apply inc|].
    split;[assumption|]. split;[assumption|]. intros q lt. specialize (cost q lt).
    destruct (Nat.leb_spec (S (pay (scores gs) u)) p),
             (Nat.leb_spec (S (pay (scores gs) u)) q);lia.
  - exists (scores gs),u. split;[intros x mem;apply in_or_app;now left|].
    split;[assumption|]. split;[symmetry;assumption|]. intros q lt.
    rewrite eq,Nat.leb_refl,(proj2 (Nat.leb_gt p q) lt).
    pose proof (@Slice.mono gs q p ltac:(lia)). lia.
Qed.

Lemma separate ss a b x :
  (exists y,In y ss /\ a<y /\ y<b /\ y<>x) \/
  (forall d,In d ss -> d<b -> d<=a \/ d=x).
Proof.
  induction ss as [|y ss ih];[right;intros d []|].
  destruct ih as [(z & mem & prop)|sub].
  - left. exists z. split;[now right|assumption].
  - destruct (le_dec y a),(lt_dec y b),(Nat.eq_dec y x);
      try solve [right;intros d [<-|mem] lt;[lia|now apply sub]].
    left. exists y. split;[now left|lia].
Qed.

(** Count copies of the sole exceptional price x. If there is a
    single remaining summand, record that price as an actual input. *)
Lemma split_pay ss w a b x : pay ss w<b ->
  (forall d,In d ss -> d<b -> d<=a \/ d=x) ->
  exists p t,p<=length w /\ pay ss w=p*x+t /\ t<=(length w-p)*a /\
    (S p=length w -> t=0 \/ In t ss).
Proof.
  intros cap sub. induction w as [|i w ih].
  - exists 0,0. cbn. auto.
  - cbn [pay] in cap. destruct (ih ltac:(lia)) as (p & t & count & cost & fit & once).
    assert (input:nth i ss 0=0 \/ In (nth i ss 0) ss).
    { destruct (lt_dec i (length ss));[right;now apply nth_In|left;apply nth_overflow;lia]. }
    assert (cases:nth i ss 0<=a \/ nth i ss 0=x).
    { destruct input;[lia|now apply sub;[assumption|lia]]. }
    cbn [length pay]. destruct cases as [small|copy].
    + exists p,(nth i ss 0+t).
      replace (S (length w)-p) with (S (length w-p)) by lia.
      rewrite Nat.mul_succ_l. split;[lia|]. split;[lia|]. split;[lia|]. intro eq.
      replace (length w-p) with 0 in fit by lia. cbn in fit.
      replace (nth i ss 0+t) with (nth i ss 0) by lia. assumption.
    + exists (S p),t. rewrite Nat.mul_succ_l. cbn [Nat.sub].
      split;[lia|]. split;[lia|]. split;[assumption|]. intros h. apply once. lia.
Qed.

Lemma forced a b k h x p t :
  N.of_nat a=100000%N -> N.of_nat b=999999%N ->
  k<=4 -> h<=4 -> k+h<=7 -> x<=S (k*a) ->
  p<=h -> b=S (p*x+t) -> t<=(h-p)*a ->
  S p=h /\ (N.of_nat t=99995%N \/ N.of_nat t=99998%N).
Proof.
  intros small big wk wh spent cap fit eq old.
  assert (top:x<=S (4*a)) by nia.
  assert (many:3<=h).
  { destruct (le_dec h 2);[|lia].
    assert (bound:t<=(2-p)*a) by (eapply Nat.le_trans;[exact old|apply Nat.mul_le_mono_r;lia]).
    nia. }
  destruct (Nat.eq_dec h 3) as [three|four].
  - subst h. assert (large:3<=p) by nia.
    replace p with 3 in * by lia. cbn [Nat.sub Nat.mul] in old,eq. lia.
  - assert (h=4) by lia. subst h. assert (small_x:x<=S (3*a)) by nia.
    assert (large:3<=p) by nia.
    destruct (Nat.eq_dec p 3) as [->|ne].
    + cbn [Nat.sub Nat.mul] in old,eq. lia.
    + replace p with 4 in * by lia. cbn [Nat.sub Nat.mul] in old,eq. lia.
Qed.

Example holes :
  Hole.possible 7 30 99995%N=false /\ Hole.possible 7 30 99998%N=false.
Proof. vm_compute. split;reflexivity. Qed.

(** The 31-slot prefix has no room for either required remainder. *)
Lemma missing gs a t :
  N.of_nat a=100000%N -> valid gs -> In (Nat.pred a) (scores gs) ->
  bill gs (Nat.pred a)<=31 -> In t (scores gs) ->
  ~ (N.of_nat t=99995%N \/ N.of_nat t=99998%N).
Proof.
  intros small ok mem room hit low.
  pose proof (@Slice.strict gs t (Nat.pred a) ltac:(lia) ltac:(lia) mem).
  destruct (@Slice.cut gs t ok hit) as (ys & good & cost & found).
  pose proof (@Distinct.necessary _ _ 30 good found ltac:(lia)) as valid_t.
  pose proof (@Hole.sound 7 30 t valid_t) as pass.
  destruct holes as [one two]. destruct low as [eq|eq];rewrite eq in pass;congruence.
Qed.

Theorem two_middles gs k a b :
  N.of_nat a=100000%N -> N.of_nat b=999999%N ->
  valid gs -> Enumerate.wide k gs -> k<=4 ->
  In (Nat.pred a) (scores gs) -> bill gs (Nat.pred a)<=31 ->
  In b (scores gs) -> bill gs b<=bill gs a+7 ->
  exists x y, In x (scores gs) /\ In y (scores gs) /\
    a<x /\ x<b /\ a<y /\ y<b /\ x<>y.
Proof.
  intros small big ok width limit member room hit cap.
  destruct (@Rows.interior gs a b 7 ltac:(lia) ltac:(lia) cap hit)
    as (x & mem & lo & hi).
  destruct (separate (scores gs) a b x) as [(y & seen & enough)|only].
  - exists x,y. split;[assumption|]. split;[assumption|lia].
  - exfalso.
    destruct (@producer gs k x width mem) as (s & u & subset & l1 & cost1 & first).
    destruct (@producer gs k b width hit) as (t & v & subset' & l2 & cost2 & second).
    specialize (first a lo). specialize (second x hi).
    assert (ceiling:x<=S (length u*a)).
    { destruct (le_dec (pay s u) (length u*a));[lia|].
      destruct (@large_operand s u a ltac:(lia)) as (y & known & more & less).
      destruct (only y (subset y known) ltac:(lia));lia. }
    destruct (@split_pay t v a b x ltac:(lia) (fun d h=>only d (subset' d h)))
      as (p & r & many & total & top & once).
    destruct (@forced a b (length u) (length v) x p r small big
      ltac:(lia) ltac:(lia) ltac:(lia) ceiling many ltac:(lia) top) as [len need].
    destruct (once len) as [zero|present];[lia|].
    exact (@missing gs a r small ok member room (subset' r present) need).
Qed.

Lemma top_five ss a b x y : 0<a -> In a ss -> In b ss -> In (Nat.pred b) ss ->
  In x ss -> In y ss -> a<x -> x<Nat.pred b -> a<y -> y<Nat.pred b -> x<>y ->
  5<=length (high (Nat.pred a) ss).
Proof.
  intros pos ma mb mp mx my lx hx ly hy diff.
  assert (uniq:NoDup [a;x;y;Nat.pred b;b]) by (repeat constructor;cbn [In];lia).
  refine (@NoDup_incl_length nat [a;x;y;Nat.pred b;b] _ uniq _).
  intros d hit. apply filter_In. split.
  - cbn [In] in hit. destruct hit as [<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
  - apply Nat.ltb_lt. cbn [In] in hit. lia.
Qed.

Lemma symbolic k gs a b : valid gs -> expense gs<=40 ->
  N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  incl [b;Nat.pred b;a;Nat.pred a] (scores gs) -> k<=4 -> Enumerate.wide k gs ->
  exists ys,valid ys /\ expense ys<=31 /\ length ys+5<=length gs /\
    In (Nat.pred a) (scores ys) /\ Enumerate.wide k ys.
Proof.
  intros ok budget small big all limit width.
  assert (ha:In a (scores gs)) by (apply all;cbn [In];auto).
  assert (hb:In b (scores gs)) by (apply all;now left).
  assert (pa:In (Nat.pred a) (scores gs)) by (apply all;cbn [In];auto).
  assert (pb:In (Nat.pred b) (scores gs)) by (apply all;cbn [In];auto).
  pose proof (@JointPrice.first gs (Nat.pred a) ok pa ltac:(lia)).
  pose proof (@Slice.strict gs (Nat.pred a) a ltac:(lia) ltac:(lia) ha).
  pose proof (@Gap.gap gs a (Nat.pred b) ltac:(lia) ltac:(lia) pb).
  pose proof (@Slice.strict gs (Nat.pred b) b ltac:(lia) ltac:(lia) hb).
  pose proof (Slice.total gs b).
  destruct (@two_middles gs k a (Nat.pred b) small ltac:(lia)
    ok width limit pa ltac:(lia) pb ltac:(lia)) as (x & y & mx & my & lx & hx & ly & hy & diff).
  pose proof (@top_five (scores gs) a b x y ltac:(lia) ha hb pb mx my lx hx ly hy diff) as five.
  destruct (@project gs (Nat.pred a) k ok width) as (ys & good & fee & eq & wide).
  exists ys. split;[assumption|]. split;[lia|]. split.
  - pose proof (partition (Nat.pred a) (scores gs)) as total.
    rewrite <-eq,!scores_length in total. lia.
  - split;[|assumption]. rewrite eq. apply filter_In. split;[assumption|apply Nat.leb_refl].
Qed.

Theorem slice k gs : valid gs -> expense gs<=40 -> incl JointTest.targets (scores gs) ->
  k<=4 -> Enumerate.wide k gs ->
  exists ys,valid ys /\ expense ys<=31 /\ length ys+5<=length gs /\
    In (Nat.pred normal_whnf_rounds) (scores ys) /\ Enumerate.wide k ys.
Proof.
  intros ok cost. exact (@symbolic k gs _ _ ok cost Limits.normal_cost Limits.eager_cost).
Qed.

Print Assumptions project.
Print Assumptions producer.
Print Assumptions separate.
Print Assumptions split_pay.
Print Assumptions forced.
Print Assumptions holes.
Print Assumptions missing.
Print Assumptions two_middles.
Print Assumptions top_five.
Print Assumptions symbolic.
Print Assumptions slice.
