(** The entire row/width frontier at optimum total cost. The
    external queries are singletons. n allows S n declarations. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable.
From Joint Require ComposePublic.
From Front Require Import HeadDecide.
From Live Require Needed Boundaries.
From Peel Require Hidden Lookup Strip Family.
From Slots Require Import Implement.
From Slots Require Compile Envelope.
From Zeta Require Import Enumerate JointTest.
From Zeta Require Rows FourRows Small Lower Ternary LetTyped Sweep LetGraph.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma any_width k gs : valid gs -> expense gs<=k -> wide k gs.
Proof.
  intros ok room. destruct (@Implement.width gs ok) as [_ width].
  eapply Forall_impl;[|exact width]. cbn. intros;lia.
Qed.

Theorem rows k n : capped k n 40 targets -> 15<=n.
Proof.
  intros (gs & ok & cost & [length' width] & sites).
  apply (@scores_iff _ _ ok) in sites.
  destruct (@Rows.slice gs ok cost sites) as (ys & good & bill & size & hit).
  pose proof (@Lower.bound _ _ _ Lower.eleven good (@any_width 31 _ good bill) bill hit). lia.
Qed.

Theorem narrow_rows k n : k<=4 -> capped k n 40 targets ->
  17<=n /\ (k<=3 -> 19<=n).
Proof.
  intros limit (gs & ok & cost & [length' width] & sites).
  apply (@scores_iff _ _ ok) in sites.
  destruct (@FourRows.slice k gs ok cost sites limit width)
    as (ys & good & bill & size & hit & cap).
  assert (more:forall l,k<=l -> wide l ys).
  { intros l le. eapply Forall_impl;[|exact cap]. cbn. intros;lia. }
  split.
  - pose proof (@Lower.bound _ _ _ Lower.twelve good (more 4 limit) bill hit). lia.
  - intro small. pose proof (@Lower.bound _ _ _ Lower.fourteen good (more 3 small) bill hit). lia.
Qed.

Definition region k n :=
  (5<=k /\ 15<=n) \/ (4<=k /\ 17<=n) \/ (3<=k /\ 19<=n).

Theorem optimal k n : capped k n 40 targets <-> region k n.
Proof.
  split.
  - intro all. pose proof (@rows k n all). unfold region.
    destruct (le_dec k 4) as [le|big];[|lia].
    destruct (@narrow_rows k n le all) as [four three].
    destruct (le_dec k 2) as [small|larger];[pose proof (@Ternary.lower k n 40 small all)|];lia.
  - intros [[wide many]|[[wide many]|[wide many]]].
    + exact (@Small.monotone _ _ _ _ k n 40 wide many (Nat.le_refl _) Small.sixteen).
    + exact (@Small.monotone _ _ _ _ k n 40 wide many (Nat.le_refl _) Small.eighteen).
    + now apply Ternary.twenty.
Qed.

Definition typed_let k n c xs :=
  exists gs,valid gs /\ expense gs<=c /\ limits k n gs /\
    forall d,In d xs -> exists j ds,LetTyped.instance gs j ds d.

Lemma translate k n c xs : typed_let k n c xs <-> capped k n c xs.
Proof.
  split;intros (gs & ok & cost & lim & sites);exists gs;split;[assumption| |assumption|];
    split;[assumption| |assumption|];split;[assumption| |assumption|];
    intros d want;destruct (sites d want) as (j & ds & site);exists j,ds;now apply LetTyped.same.
Qed.

Definition source limit k n c xs :=
  exists f rs env,check_declarations f [] rs=Accept env /\
    Envelope.operands (Sweep.table limit env)<=c /\
    narrow k n (Sweep.table limit env) /\ queries (Sweep.table limit env) xs.

Lemma unchanged limit a gs : Sweep.table limit (Hidden.rows a gs)=Hidden.rows a gs.
Proof.
  unfold Sweep.table. induction gs as [|w gs ih];[reflexivity|].
  cbn [Hidden.rows map]. rewrite ih. f_equal.
  destruct limit as [|[|lim]];destruct w;reflexivity.
Qed.

Theorem public limit k n c xs : (forall d,In d xs -> 0<d) ->
  (source limit k n c xs <-> run k n c xs=true).
Proof.
  intro pos. split.
  - intros (f & rs & env & ok & budget & [size width] & asks).
    destruct (@JointTest.compile _ _ width) as (gs & good & len & cost & cap & cover).
    apply bounded. exists gs. split;[assumption|]. split;[exact (Nat.le_trans _ _ _ cost budget)|].
    split;[rewrite len;unfold Strip.erase;now rewrite length_map|]. split;[assumption|].
    intros d want. destruct (asks d want) as (x & ds & r & hit & eq).
    specialize (cover x). rewrite (@Needed.spelled _ _ _ _
      (Lookup.chronological (@Sweep.admitted limit _ _ _ ok)) hit),eq in cover.
    destruct cover as [zero|mem];[pose proof (pos d want);lia|assumption].
  - intro yes. apply typed_run in yes as (gs & good & budget & [size width] & all).
    exists 2,(Hidden.inputs (D (leaf 0)) gs),(Hidden.rows (D (leaf 0)) gs).
    rewrite unchanged. split;[apply Hidden.public;[assumption|apply ComposePublic.cheap]|].
    split;[now rewrite Envelope.charge|]. split;[|now apply reads].
    split;[now rewrite Hidden.size|now apply widths].
Qed.

Theorem frontier limit k n :
  (source limit k n 40 targets <-> region k n) /\
  (typed_let k n 40 targets <-> region k n).
Proof.
  rewrite (@public limit k n 40 targets Boundaries.positive),<-typed_run,translate.
  split;apply optimal.
Qed.

Print Assumptions any_width.
Print Assumptions rows.
Print Assumptions narrow_rows.
Print Assumptions optimal.
Print Assumptions translate.
Print Assumptions unchanged.
Print Assumptions public.
Print Assumptions frontier.
