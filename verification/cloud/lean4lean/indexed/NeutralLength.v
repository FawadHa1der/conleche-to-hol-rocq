(** Truncate each call word immediately after its first blocked
    call. This preserves expansion time and the stopping name.
    Every other letter in the returned word costs a distinct
    discarded position in the original graph or the query. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows ComposeData ArrowMachine BottomView PickTable
  NeutralRead NeutralCost NeutralBound.
From Joint Require NeutralBoundPeak NeutralBoundSharp ComposeOpt ComposeSwitch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation space xs := (ComposeData.size (erase xs)).

Definition project (p:summary) : summary := (fst p,firstn 1 (snd p)).
Fixpoint trim ds (w:word) :=
  match w with
  | []=>[]
  | i::u=>match snd (nth i ds zero) with []=>i::trim ds u | _::_=>[i] end
  end.
Fixpoint prune (xs:rows) : rows :=
  match xs with
  | []=>[]
  | o::ys=>option_map (trim (costs ys)) o::prune ys
  end.

Lemma lookup ds i : nth i (map project ds) zero=project (nth i ds zero).
Proof. change zero with (project zero) at 1. apply map_nth. Qed.
Lemma short ds w : length (trim ds w)<=length w.
Proof.
  induction w as [|i w ih];[reflexivity|].
  cbn [trim]. destruct (snd (nth i ds zero));cbn [length];lia.
Qed.

Lemma run ds w : plan (map project ds) (trim ds w)=project (plan ds w).
Proof.
  induction w as [|i w ih];[reflexivity|].
  cbn [trim plan]. destruct (nth i ds zero) as [d [|j u]] eqn:e;
    cbn [snd plan];rewrite lookup,e;[|reflexivity].
  cbn [project fst snd firstn]. rewrite ih. now destruct (plan ds w).
Qed.

Lemma rows_kept xs : length (prune xs)=length xs.
Proof. induction xs;cbn [prune length];congruence. Qed.

Lemma table xs : costs (prune xs)=map project (costs xs).
Proof.
  induction xs as [|o xs ih];[reflexivity|].
  cbn [prune costs]. rewrite rows_kept,ih,map_app.
  destruct o as [w|];[|reflexivity]. cbn [option_map charge]. rewrite run.
  now destruct (plan (costs xs) w).
Qed.

Definition allowance (ds:list summary) m n :=
  m<=n /\ forall i,m+length (snd (nth i ds zero))<=S n.

Lemma word_room ds m n w : allowance ds m n ->
  m+length (trim ds w)+length (snd (plan ds w))<=S (n+length w).
Proof.
  intros [le ok]. induction w as [|i w ih];[cbn;lia|].
  specialize (ok i). cbn [trim plan]. destruct (nth i ds zero) as [d [|j u]].
  - destruct (plan ds w). cbn [snd length] in *. lia.
  - cbn [snd]. rewrite length_app. cbn [length snd] in *. lia.
Qed.

Theorem saved xs : allowance (costs xs) (space (prune xs)) (space xs).
Proof.
  induction xs as [|o xs ih].
  - split;[reflexivity|]. intros [|i];cbn;lia.
  - change (allowance (costs xs++[charge (costs xs) (length xs) o])
      (S (length (body_of (option_map (trim (costs xs)) o))+space (prune xs)))
      (S (length (body_of o)+space xs))).
    assert (le:length (body_of (option_map (trim (costs xs)) o))<=length (body_of o))
      by (destruct o;[apply short|reflexivity]).
    destruct ih as [lim known]. split;[lia|]. intro i.
    destruct (Nat.lt_ge_cases i (length (costs xs))) as [lt|ge].
    + rewrite app_nth1 by assumption. specialize (known i). lia.
    + rewrite app_nth2 by assumption.
      destruct (i-length (costs xs)) as [|[|n]];try (cbn [nth snd zero length];lia).
      destruct o as [w|];[|cbn [option_map body_of nth snd charge length];lia].
      pose proof (@word_room (costs xs) _ _ w (conj lim known)) as room.
      cbn [nth charge body_of option_map]. destruct (plan (costs xs) w).
      cbn [snd] in *. lia.
Qed.

Theorem compression xs w d i u : plan (costs xs) w=(d,i::u) ->
  let ys:=prune xs in let v:=trim (costs xs) w in
  plan (costs ys) v=(d,[i]) /\ budget ys v+length u<=budget xs w.
Proof.
  intro path. cbv zeta. split.
  - now rewrite table,run,path.
  - pose proof (word_room w (saved xs)) as bound. rewrite path in bound.
    cbn [snd length] in bound. unfold budget. lia.
Qed.

Theorem maximum xs w d i u n : plan (costs xs) w=(d,i::u) ->
  budget xs w<=n+2+length u -> d<=ComposeOpt.peak n.
Proof.
  intros path room. destruct (@compression xs w d i u path) as [route size].
  exact (@NeutralBoundPeak.stopped _ _ d [i] n route ltac:(discriminate) ltac:(lia)).
Qed.

Theorem minimum ns a env xs w g t d i u :
  accept ns a env=Some xs -> below (length xs) w -> program g (body t) ->
  plan (costs xs) w=(d,i::u) -> ComposeSwitch.switches env g (calls ns w (body t)) ->
  43+length u<=budget xs w.
Proof.
  intros read small pg route sw.
  destruct (proj1 (@NeutralBoundSharp.criterion ns a env xs w g t d i u read small pg route) sw) as [lo _].
  apply Nat.nlt_ge. intro bad.
  pose proof (@maximum xs w d i u 40 route ltac:(lia)) as cost.
  exact (proj1 (Nat.le_ngt _ _) lo (Nat.le_lt_trans _ _ _ cost ComposeOpt.forty)).
Qed.
Print Assumptions lookup.
Print Assumptions short.
Print Assumptions run.
Print Assumptions rows_kept.
Print Assumptions table.
Print Assumptions word_room.
Print Assumptions saved.
Print Assumptions compression.
Print Assumptions maximum.
Print Assumptions minimum.
