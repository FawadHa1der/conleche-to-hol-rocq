(** Minimize rows for a policy disagreement on a binary singleton
    exposing a local lambda program. The lower bound permits any
    admitted declarations. The upper bound uses one closed typed
    identity family with a common expansion trace. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows ArrowMachine BottomView BottomSelf SeedTower ComposeTable.
From Joint Require ComposeSwitch.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Double Chronology Rigid.
From Count Require Gap Limits Spectrum Cliff Realize.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition separates n :=
  exists f rs env x ds g t,
    check_declarations f [] rs=Accept env /\ length env=n /\ Double.arity env 2 /\
    decide env [x]=Some (ds,[]) /\ program g (body t) /\
    ComposeSwitch.switches env g (wrap [x] (body t)).

Definition typed n :=
  exists gs j ds d,length gs=n /\ Realize.instance gs j ds d /\
    forall b, ComposeSwitch.switches (table (D b) gs) empty_context
      (calls [j] (body (ident b))).

Lemma lower n : separates n -> 17<=n.
Proof.
  intros (f & rs & env & x & ds & g & t & ok & <- & width & hit & pg & switches).
  apply (@Cliff.difference _ _ _ _ _ hit pg) in switches as [large _].
  destruct (le_dec (length env) 16) as [short|];[|lia].
  pose proof (@Cliff.small env x ds [] (@Chronology.chronological _ _ _ ok) width hit short).
  lia.
Qed.

Lemma power n : 17<=n -> exists d,0<d /\ N.of_nat (S d)=131072%N /\ Spectrum.possible n d.
Proof.
  intro le. destruct (Gap.powers 17) as (t & ok & len & hit).
  assert (binary:N.of_nat (2^17)=131072%N) by (rewrite Nat2N.inj_pow;reflexivity).
  generalize (2^17) binary hit. intros [|d] eq i;[discriminate|].
  exists d. split;[lia|]. split;[assumption|].
  apply Spectrum.exact. exists t. split;[assumption|]. split;[lia|assumption].
Qed.

Lemma witness n : 17<=n -> typed n.
Proof.
  intro le. destruct (power le) as (d & pos & price & cost).
  destruct (@Realize.realize n d pos cost) as (gs & j & ds & size & yes).
  exists gs,j,ds,d. split;[assumption|]. split;[assumption|].
  intros b. destruct yes as (_ & _ & _ & _ & _ & all).
  destruct (all b) as (_ & _ & _ & _ & _ & test). apply test.
  pose proof Limits.normal_cost. pose proof Limits.eager_cost. lia.
Qed.

Lemma forget_types n : typed n -> separates n.
Proof.
  intros (gs & j & ds & d & size & (_ & _ & _ & _ & [batch _] & all) & yes).
  destruct (all (leaf 0)) as (width & hit & _).
  exists 2,(inputs (D (leaf 0)) gs),(table (D (leaf 0)) gs),(index j),ds,
    empty_context,(ident (leaf 0)). split;[exact batch|].
  split;[now rewrite length_table|]. split;[exact width|].
  split;[exact hit|]. split;[apply ComposeSwitch.local_identity|exact (yes (leaf 0))].
Qed.

Theorem minimum n : (separates n <-> 17<=n) /\ (typed n <-> 17<=n).
Proof. split;split;auto using lower,witness,forget_types. Qed.

Theorem unique f rs env x ds g t :
  check_declarations f [] rs=Accept env -> length env=17 -> Double.arity env 2 ->
  decide env [x]=Some (ds,[]) -> program g (body t) ->
  ComposeSwitch.switches env g (wrap [x] (body t)) ->
  Rigid.ladder_at env 2 16 x /\ N.of_nat (length ds)=131071%N.
Proof.
  intros ok size width hit pg switches.
  apply (@Cliff.first f rs env x ds g t ok size width hit pg) in switches as [form _].
  split;[assumption|].
  rewrite (proj2 (@Rigid.extremal env 2 16 x ds [] (@Chronology.chronological _ _ _ ok)
    width ltac:(lia) size hit) (conj form eq_refl)). reflexivity.
Qed.

Print Assumptions lower.
Print Assumptions power.
Print Assumptions witness.
Print Assumptions forget_types.
Print Assumptions minimum.
Print Assumptions unique.
