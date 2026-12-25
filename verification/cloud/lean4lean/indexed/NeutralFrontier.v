(** Sharp size versus residual length. The extra m letters may
    all repeat the same terminal. Exact types and names are part of
    the admitted witness but not of the call-graph size. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ArrowMachine PickTable NeutralRead NeutralCost NeutralBound NeutralBatch.
From Joint Require NeutralLength NeutralLengthExact ComposeOpt ComposeSwitch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition reaches a m B d :=
  exists ns env xs w i u,
    accept ns a env=Some xs /\ below (length xs) w /\
    budget xs w<=B /\ length u=m /\ plan (costs xs) w=(d,i::u) /\
    check_declarations (limit a xs) [] (requests ns a [] xs)=Accept env.

Theorem frontier n m a :
  reaches a m (n+2+m) (ComposeOpt.peak n) /\
  forall d,reaches a m (n+2+m) d -> d<=ComposeOpt.peak n.
Proof.
  split.
  - destruct (NeutralLengthExact.exact n m a) as (xs & w & i & cost & small & plan' & ok & read).
    exists (NeutralLengthExact.names xs),(NeutralLengthExact.table a xs),xs,w,i,(repeat i m).
    rewrite repeat_length. split;[assumption|]. split;[assumption|].
    split;[lia|]. split;[reflexivity|]. now split.
  - intros d (ns & env & xs & w & i & u & _ & _ & room & len & route & _).
    exact (@NeutralLength.maximum xs w d i u n route ltac:(lia)).
Qed.

Theorem threshold a m B g t : program g (body t) ->
  ((exists ns env xs w d i u,
      accept ns a env=Some xs /\ below (length xs) w /\
      budget xs w<=B /\ length u=m /\ plan (costs xs) w=(d,i::u) /\
      check_declarations (limit a xs) [] (requests ns a [] xs)=Accept env /\
      ComposeSwitch.switches env g (calls ns w (body t))) <-> 43+m<=B).
Proof.
  intro pg. split.
  - intros (ns & env & xs & w & d & i & u & read & vis & le & len & route & _ & sw).
    pose proof (@NeutralLength.minimum ns a env xs w g t d i u read vis pg route sw). lia.
  - intro room. destruct (NeutralLengthExact.switch m a)
      as (xs & w & i & cost & vis & route & checked & read & raw & sw & _).
    exists (NeutralLengthExact.names xs),(NeutralLengthExact.table a xs),xs,w,
      (ComposeOpt.peak 41),i,(repeat i m). rewrite repeat_length.
    split;[assumption|]. split;[assumption|]. split;[lia|]. split;[reflexivity|].
    split;[exact route|]. split;[assumption|now apply sw].
Qed.
Print Assumptions frontier.
Print Assumptions threshold.
