(** Direct agreement on every success of the old inference test,
    including negative answers. Neither the prior nor the output
    environment is required to have been built from empty. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable NeutralRead NeutralCost.
From Joint Require NeutralRaw NeutralProbe MixedProbe MixedCases ComposeInfer.
From Front Require HeadScan.
From Bridge Require Import Observe.
From Bridge Require Agreement Chronology Fast CostTable.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition pass (o:observation) := match o with Pass=>true | _=>false end.

Lemma dictionary ns a out xs w d r :
  accept ns a out=Some xs -> below (length xs) w -> plan (costs xs) w=(d,r) ->
  option_map pass (classify out (Agreement.spell ns w))=Some (NeutralProbe.transparent d r).
Proof.
  intros read small price.
  destruct (@Agreement.agreement ns a out xs w d r read small price) as [(ds & len & hit) endp].
  unfold classify. rewrite hit,len. unfold inspect,NeutralProbe.transparent.
  destruct (d<?normal_whnf_rounds);[|reflexivity].
  destruct r;[reflexivity|]. cbn [Agreement.spell map] in endp |- *. now rewrite endp.
Qed.

Theorem compare env rs names f out b :
  MixedProbe.run env rs names f=Some (out,b) ->
  option_map pass (classify out names)=Some b.
Proof.
  intro ok. destruct (@MixedProbe.forward env rs names f out b ok) as (p & a & w & hit & test).
  pose proof (proj2 (@MixedProbe.link env rs names f p a w out hit)) as names'.
  unfold NeutralProbe.run in test.
  destruct (NeutralRaw.run f p a env rs) as [ds|];[|discriminate].
  destruct (accept _ _ _) as [xs|] eqn:read;[|discriminate].
  destruct (forallb _ _) eqn:small;[|discriminate]. apply ComposeInfer.inside in small.
  destruct (plan _ _) as [d r] eqn:cost. injection test as -> <-.
  rewrite <-names'. exact (@dictionary _ a out xs w d r read small cost).
Qed.

Theorem public f rs env more names k out b :
  check_declarations f [] rs=Accept env ->
  MixedProbe.run env more names k=Some (out,b) ->
  option_map pass (Fast.run out names)=Some b.
Proof.
  intros batch ok. pose proof (proj1 (@MixedProbe.total env more names k out)
    (ex_intro _ b ok)) as [_ admitted].
  rewrite Fast.exact by exact (@Chronology.extend k env more out admitted
    (@Chronology.chronological f rs env batch)).
  exact (@compare env more names k out b ok).
Qed.

Import MixedCases.

Example unseen :
  check_declarations 6 [] (start++[fresh])=Accept added /\
  Fast.run added [r;z]=Some (Hold r [z]) /\ Fast.run added [z]=Some Fail /\
  check 5 added [] g hidden (paint b)=Reject UnknownConstant.
Proof. vm_compute. repeat split. Qed.

Example beyond :
  check_declarations 6 [] (start++[proposal;fresh])=Accept completed /\
  check 5 completed [] g hidden (paint b)=Accept tt /\
  Fast.run completed [r;z]=Some (Hold r [z]) /\ Fast.run completed [z]=None /\
  ~exists prior a,Joint.MixedFast.form prior a expanded [fresh] [r;z].
Proof. repeat split;try (vm_compute;reflexivity). exact MixedCases.outside. Qed.

Import CostTable.Test.
Example across :
  check_declarations 3 [] (batch 16)=Accept (graph 16) /\
  CostTable.plan (CostTable.table (graph 15)) [key 15]=(65535%N,[]) /\
  CostTable.plan (CostTable.table (graph 16)) [key 16]=(131071%N,[]) /\
  Fast.run (graph 15) [key 15]=Some Pass /\ Fast.run (graph 16) [key 16]=Some Fail.
Proof. vm_compute. repeat split. Qed.

Print Assumptions dictionary.
Print Assumptions compare.
Print Assumptions public.
Print Assumptions unseen.
Print Assumptions beyond.
Print Assumptions across.
