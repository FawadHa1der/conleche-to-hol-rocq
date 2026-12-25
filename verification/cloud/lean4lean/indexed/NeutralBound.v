(** Replacing assumptions by forwarding identities gives an exact
    conservation law. The hypothetical remaining work is precisely
    the price of the unexpanded residual in that same graph. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ArrowMachine PickTable NeutralRead NeutralCost.
From Joint Require NeutralRun ComposeMax ComposeImage ComposeThreshold.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition body_of (o:option word) := match o with Some w=>w | None=>[] end.
Definition erase (xs:rows) := map body_of xs.
Definition budget xs w := ComposeData.size (erase xs)+length (w:word).
Lemma erased ns a env xs : visible ns a env xs -> valid (erase xs).
Proof.
  induction xs as [|[w|] xs ih];[intro;exact I| |];intros [vis hit];split;try (now apply ih).
  - unfold erase. rewrite length_map. exact (proj1 hit).
  - constructor.
Qed.

Definition consistent (ds:list summary) (ps:list nat) :=
  forall i,i<length ds ->
  let '(d,r):=nth i ds zero in
  below (length ds) r /\ nth i ps 0=d+pay ps r.
Lemma word_law ds ps w : consistent ds ps -> below (length ds) w ->
  let '(d,r):=plan ds w in below (length ds) r /\ pay ps w=d+pay ps r.
Proof.
  intro ok. induction 1 as [|i u lt vis ih];[split;constructor|].
  specialize (ok i lt). cbn [plan pay]. destruct (nth i ds zero) as [d [|j r]].
  - destruct (plan ds u) as [e s]. destruct ih as [small eq].
    split;[assumption|]. cbn [pay] in ok. lia.
  - destruct ok as [small eq]. split;[apply Forall_app;auto|]. rewrite pay_app. lia.
Qed.
Lemma snoc ps p w : below (length ps) w -> pay (ps++[p]) w=pay ps w.
Proof.
  induction 1 as [|i w lt _ ih];[reflexivity|]. cbn [pay]. now rewrite app_nth1,ih.
Qed.
Lemma row_law xs : valid (erase xs) -> consistent (costs xs) (scores (erase xs)).
Proof.
  induction xs as [|o xs ih];[intros _ i lt;inversion lt|].
  change (valid (body_of o::erase xs) -> consistent (costs (o::xs)) (scores (body_of o::erase xs))).
  intros [small good] i lt. specialize (ih good).
  assert (len:length (scores (erase xs))=length (costs xs)) by
    (rewrite scores_length,NeutralCost.size;apply length_map).
  cbn [costs scores] in *. rewrite length_app in lt. cbn [length] in lt.
  destruct (Nat.eq_dec i (length (costs xs))) as [->|ne].
  - rewrite !app_nth2,len,Nat.sub_diag by lia.
    rewrite length_app,NeutralCost.size. cbn [length nth]. destruct o as [w|].
    + assert (vis:below (length (costs xs)) w)
        by (rewrite NeutralCost.size;unfold erase in small;rewrite length_map in small;exact small).
      pose proof (word_law ih vis) as cost. cbn [charge body_of]. destruct (plan (costs xs) w).
      destruct cost as [ok eq]. split.
      * rewrite NeutralCost.size in ok. eapply Forall_impl;[|exact ok]. cbn;intros;lia.
      * rewrite snoc by (rewrite len;assumption). lia.
    + split;[constructor;[lia|constructor]|].
      cbn [pay charge body_of]. rewrite app_nth2,len,NeutralCost.size,Nat.sub_diag by
        (rewrite len,NeutralCost.size;lia). reflexivity.
  - rewrite !app_nth1 by lia. specialize (ih i ltac:(lia)).
    destruct (nth i (costs xs) zero) as [d r]. destruct ih as [ok eq]. split.
    + rewrite length_app. eapply Forall_impl;[|exact ok]. cbn;intros;lia.
    + rewrite snoc by (rewrite len;assumption). assumption.
Qed.
Lemma cost_length gs w : below (length gs) w -> length w<=pay (scores gs) w.
Proof.
  assert (pos:forall i,i<length gs -> 0<nth i (scores gs) 0).
  { induction gs as [|v gs ih];[intros;cbn in *;lia|]. intros i lt. cbn [length] in lt.
    cbn [scores]. destruct (Nat.eq_dec i (length gs)) as [->|ne].
    - rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia). cbn [nth]. lia.
    - rewrite app_nth1 by (rewrite scores_length;lia). apply ih. lia. }
  induction 1 as [|i u lt _ ih];[reflexivity|]. cbn [length pay]. specialize (pos i lt). lia.
Qed.
Theorem conservation xs w d r : valid (erase xs) -> below (length xs) w ->
  plan (costs xs) w=(d,r) ->
  pay (scores (erase xs)) w=d+pay (scores (erase xs)) r /\
  d+length r<=pay (scores (erase xs)) w.
Proof.
  intros ok vis route.
  pose proof (@word_law _ _ w (@row_law xs ok) ltac:(now rewrite NeutralCost.size)) as law.
  rewrite route in law. destruct law as [small eq].
  rewrite NeutralCost.size in small. split;[assumption|].
  pose proof (@cost_length (erase xs) r ltac:(unfold erase;now rewrite length_map)). lia.
Qed.
Theorem upper ns a env xs w d r : visible ns a env xs -> below (length xs) w ->
  plan (costs xs) w=(d,r) ->
  d<=pay (scores (erase xs)) w /\ (d=pay (scores (erase xs)) w <-> r=[]).
Proof.
  intros vis small route.
  destruct (@conservation xs w d r (erased vis) small route) as [eq le].
  split;[lia|]. destruct r;cbn [length pay] in *;[split;auto;lia|split;[lia|discriminate]].
Qed.

Section Policy.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (xs:rows) (w:word)
  (ps:list name) (g:context) (x:expr).
Hypotheses (read:accept ns a env=Some xs) (vis:below (length xs) w) (pg:program g x).
Definition agree f :=
  whnf_method (checker_mode NormalReduction f env ps) g (calls ns w x)=
  whnf_method (checker_mode EagerReduction f env ps) g (calls ns w x).
Lemma enough d r f : plan (costs xs) w=(d,r) -> d<normal_whnf_rounds -> agree f.
Proof.
  intros route fits. unfold agree. destruct f as [|f];[reflexivity|].
  rewrite (@NeutralRun.method ns a env xs w d r NormalReduction ps g _ f read vis route pg),
    (@NeutralRun.method ns a env xs w d r EagerReduction ps g _ f read vis route pg).
  destruct r;cbn [NeutralRun.result_at whnf_round_limit];unfold ComposeImage.answer;
    rewrite (proj2 (Nat.ltb_lt _ _) fits),
      (proj2 (Nat.ltb_lt _ _) (Nat.lt_trans _ _ _ fits ComposeThreshold.limits));reflexivity.
Qed.
Theorem small f : budget xs w<=40 -> agree f.
Proof.
  intro room. destruct (plan (costs xs) w) as [d r] eqn:route.
  apply (@enough d r f route). destruct (proj1 (@slice _ _ _ _) read) as [_ [_ ok]].
  exact (Nat.le_lt_trans _ _ _ (proj1 (@upper _ _ _ _ _ _ _ ok vis route))
    (@ComposeMax.small (erase xs) w room)).
Qed.
End Policy.

Print Assumptions erased.
Print Assumptions word_law.
Print Assumptions snoc.
Print Assumptions row_law.
Print Assumptions cost_length.
Print Assumptions conservation.
Print Assumptions upper.
Print Assumptions enough.
Print Assumptions small.
