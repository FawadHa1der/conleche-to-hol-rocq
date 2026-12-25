(** Attaining a prescribed residual length. Once the terminal is
    reached, every later call in the query is returned untouched. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ArrowMachine PickTable NeutralRead NeutralCost NeutralBound NeutralBatch.
From Joint Require NeutralRun NeutralBoundExact NeutralBoundSharp
  ComposeImage ComposeOpt ComposeSwitch NeutralRaw PickCert.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma suffix ds w d i r u : plan ds w=(d,i::r) ->
  plan ds (w++u)=(d,i::(r++u)).
Proof.
  induction w as [|j w ih] in d,i,r|-*;[discriminate|].
  cbn [plan List.app]. destruct (nth j ds zero) as [e [|k s]].
  - destruct (plan ds w) as [f v]. intro yes. injection yes as <- ->.
    now rewrite (ih f i r eq_refl).
  - intro yes. injection yes as <- <- <-. now rewrite app_assoc.
Qed.

Lemma in_range ns a env xs w d i :
  accept ns a env=Some xs -> below (length xs) w ->
  plan (costs xs) w=(d,[i]) -> i<length xs.
Proof.
  intros read vis route. apply slice in read as [_ [_ see]].
  pose proof (@word_law _ _ w (@row_law xs (erased see)) ltac:(now rewrite NeutralCost.size)) as law.
  rewrite route,NeutralCost.size in law. exact (Forall_inv (proj1 law)).
Qed.

Definition names xs := NeutralBoundExact.names (length (xs:rows)).
Definition table a xs := install (names xs) a [] [] xs.

Theorem exact n m a : exists xs w i,
  budget xs w=n+2+m /\ below (length xs) w /\
  plan (costs xs) w=(ComposeOpt.peak n,repeat i (S m)) /\
  check_declarations (limit a xs) [] (requests (names xs) a [] xs)=Accept (table a xs) /\
  accept (names xs) a (table a xs)=Some xs.
Proof.
  destruct (NeutralBoundExact.exact n a) as (xs & w & i & cost & vis & route & checked & read).
  pose proof (@in_range _ _ _ _ _ _ _ read vis route) as bound.
  exists xs,(w++repeat i m),i. split.
  - unfold budget in *. rewrite length_app,repeat_length. lia.
  - split.
    + apply Forall_app. split;[exact vis|]. apply Forall_forall.
      intros j mem. apply repeat_spec in mem. now subst j.
    + split;[exact (@suffix _ _ _ _ _ (repeat i m) route)|now split].
Qed.

Lemma eager ns a env xs w g x d i r :
  accept ns a env=Some xs -> below (length xs) w -> program g x ->
  plan (costs xs) w=(d,i::r) -> d<eager_whnf_rounds ->
  whnf_method (checker_mode EagerReduction 3 env []) g (calls ns w x)=
    Accept (calls ns (i::r) x).
Proof.
  intros read vis pg route fits.
  rewrite (@NeutralRun.method ns a env xs w d _ EagerReduction [] g x 2 read vis route pg).
  cbn [NeutralRun.result_at whnf_round_limit].
  assert (fee:ComposeImage.need (S d)<=2) by (destruct d;cbn [ComposeImage.need];lia).
  rewrite (proj2 (Nat.leb_le _ _) fee),(proj2 (Nat.ltb_lt _ _) fits). reflexivity.
Qed.

Lemma titles ns a xs : length xs<=length ns ->
  NeutralRaw.names [] (requests ns a [] xs)=firstn (length xs) ns.
Proof.
  unfold NeutralRaw.names. cbn [List.app].
  induction xs as [|o xs ih];[reflexivity|].
  cbn [requests length]. intro len.
  rewrite map_app,ih,app_nil_r,PickCert.prefix by lia. destruct o;reflexivity.
Qed.

Lemma raw a xs :
  check_declarations (limit a xs) [] (requests (names xs) a [] xs)=Accept (table a xs) ->
  accept (names xs) a (table a xs)=Some xs ->
  NeutralRaw.run (limit a xs) [] a [] (requests (names xs) a [] xs)=Some (table a xs).
Proof.
  intros yes read. apply slice in read as [sep [len vis]].
  apply NeutralRaw.exact. split;[|exact yes].
  unfold NeutralRaw.grammar. rewrite titles by lia.
  replace (firstn (length xs) (names xs)) with (names xs) by (rewrite len,firstn_all;reflexivity).
  split;[exact sep|]. exists [],xs. split;[reflexivity|]. split;[exact I|]. split;[reflexivity|].
  apply NeutralBoundExact.in_scope;[|lia]. now apply NeutralBoundExact.valid_order,(erased vis).
Qed.

Lemma blocked ns a env xs w g x d i r :
  accept ns a env=Some xs -> below (length xs) w -> program g x ->
  plan (costs xs) w=(d,i::r) -> normal_whnf_rounds<=d ->
  ~exists f y,whnf f env [] g (calls ns w x)=Accept y.
Proof.
  intros read vis pg route too_long [[|f] [y yes]];[discriminate|].
  unfold whnf in yes. destruct (core_supported _ _) in yes;[|discriminate].
  unfold checker in yes.
  rewrite (@NeutralRun.method ns a env xs w d _ NormalReduction [] g x f read vis route pg) in yes.
  cbn [NeutralRun.result_at whnf_round_limit] in yes.
  rewrite (proj2 (Nat.ltb_ge _ _) too_long),andb_false_r in yes. discriminate.
Qed.

Theorem switch m a : exists xs w i,
  budget xs w=43+m /\ below (length xs) w /\
  plan (costs xs) w=(ComposeOpt.peak 41,repeat i (S m)) /\
  check_declarations (limit a xs) [] (requests (names xs) a [] xs)=Accept (table a xs) /\
  accept (names xs) a (table a xs)=Some xs /\
  NeutralRaw.run (limit a xs) [] a [] (requests (names xs) a [] xs)=Some (table a xs) /\
  (forall g t,program g (body t) ->
     ComposeSwitch.switches (table a xs) g (calls (names xs) w (body t))) /\
  forall g x,program g x ->
    ComposeSwitch.switches (table a xs) g (calls (names xs) w x) /\
    whnf_method (checker_mode EagerReduction 3 (table a xs) []) g (calls (names xs) w x)=
      Accept (calls (names xs) (repeat i (S m)) x).
Proof.
  destruct (exact 41 m a) as (xs & w & i & cost & vis & route & checked & read).
  exists xs,w,i. split;[exact cost|]. split;[exact vis|]. split;[exact route|].
  split;[exact checked|]. split;[exact read|]. split;[exact (@raw _ _ checked read)|]. split.
  - intros g t pg. exact (proj2 (@NeutralBoundSharp.criterion _ a _ _ w g t (ComposeOpt.peak 41)
      i (repeat i m) read vis pg route) ComposeOpt.crossing).
  - intros g x pg. pose proof (@eager _ a _ _ w g x (ComposeOpt.peak 41) i (repeat i m)
      read vis pg route (proj2 ComposeOpt.crossing)) as yes.
    split;[|exact yes]. split.
    + exact (@blocked _ a _ _ w g x (ComposeOpt.peak 41) i (repeat i m)
        read vis pg route (proj1 ComposeOpt.crossing)).
    + exists (calls (names xs) (repeat i (S m)) x),3. exact yes.
Qed.

Print Assumptions suffix.
Print Assumptions in_range.
Print Assumptions exact.
Print Assumptions eager.
Print Assumptions titles.
Print Assumptions raw.
Print Assumptions blocked.
Print Assumptions switch.
