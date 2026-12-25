(** A bare constant can encounter a callback on the last call of
    a word, or recursively on the last call of that declaration's
    body. Count all successful unfoldings before the first decline.
    The table stores a single optional offset per definition. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ComposeStep ComposeRun ComposeImage PickTable.
From Joint Require PolicyHead PolicyLocal PickRead PickRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition hook n := name_eqb n core_reduce_bool_name || name_eqb n core_reduce_nat_name.
Definition advance d (stop:option nat) := option_map (Nat.add d) stop.
Fixpoint offset (ds:list nat) (bs:list (option nat)) (w:word) :=
  match w with
  | []=>None
  | i::u=>match u with
    | []=>nth i bs None
    | _::_=>advance (nth i ds 0) (offset ds bs u)
    end
  end.
Definition next ns i j := if hook (at_name ns i) then Some 0 else option_map S j.
Fixpoint marks ns (gs:graph) : list (option nat) :=
  match gs with
  | []=>[]
  | w::xs=>let bs:=marks ns xs in
    bs++[next ns (length xs) (offset (scores xs) bs w)]
  end.
Lemma size ns gs : length (marks ns gs)=length gs.
Proof.
  induction gs;[reflexivity|]. cbn [marks length]. rewrite length_app,IHgs. cbn;lia.
Qed.

(** The same depth and round guards apply on the failing round. *)
Fixpoint blocked (f k:nat) p m : result expr :=
  match m with
  | 0=>Decline OutOfFuel
  | S r=>if enter p f then
    match k with
    | 0=>Decline UnsupportedExpression
    | S j=>blocked f j true r
    end else Decline OutOfFuel
  end.

Lemma price f k m :
  blocked f k false m =
    if (need (S k)<=?f) && (k<?m) then Decline UnsupportedExpression else Decline OutOfFuel.
Proof.
  assert (deep:forall j r,2<=f -> blocked f j true r =
    if j<?r then Decline UnsupportedExpression else Decline OutOfFuel).
  { induction j;intros [|r] le;try reflexivity;
      cbn [blocked enter];rewrite (proj2 (Nat.leb_le _ _) le);auto. }
  destruct k as [|k],f as [|[|f]],m as [|m];try reflexivity.
  - destruct k,m;reflexivity.
  - apply deep;lia.
Qed.

Section Bare.
Variables (ns:list name) (mode:reduction_mode) (env:environment)
  (ps:list name) (g:context) (a:Arrows.tree) (f:nat) (arg:name) (ls:list level).
Let t := EConst arg ls.
Local Abbreviation step := (PolicyLocal.step mode env ps g f).
Local Abbreviation run m := (run_whnf_rounds m step).
Definition outcome x d j := forall p m, run m (start a p x) =
  match j with
  | Some k=>blocked f k p m
  | None=>skip mode env ps g a f d p m t
  end.

Lemma prepend x y d e j : leads mode env ps g a f x d y -> outcome y e j ->
  outcome x (d+e) (advance d j).
Proof.
  intros ok fin. destruct j as [k|];[|exact (ComposeStep.compose ok fin)].
  intros p m. rewrite ok. clear ok. induction d in m,p|-*;[apply fin|].
  destruct m;[reflexivity|]. cbn [skip Nat.add advance option_map blocked].
  destruct (enter p f);auto.
Qed.

Lemma first i w p :
  find_decl (at_name ns i) env=Some (node ns a i w) ->
  step (start a p (call ns i t)) =
  if enter p f then
    if hook (at_name ns i) then Decline UnsupportedExpression
    else Accept (WhnfContinue (EApp (value ns a w) t))
  else Decline OutOfFuel.
Proof.
  intro hit. destruct f as [|n];[destruct p;reflexivity|].
  assert (one:PolicyLocal.step mode env ps g (S n) (call ns i t)=
    if hook (at_name ns i) then Decline UnsupportedExpression
    else Accept (WhnfContinue (EApp (value ns a w) t))).
  { unfold hook. destruct (_ || _) eqn:h.
    - apply (@PolicyHead.blocked env _ exposed _ _ hit mode n ps g t).
      unfold t,core_reduce_native. now rewrite h.
    - apply (@PolicyHead.call env _ exposed _ _ hit mode n ps g t).
      unfold t,core_reduce_native. now rewrite h. }
  destruct p;[|exact one]. destruct n as [|n];[reflexivity|].
  unfold PolicyLocal.step,whnf_round_step in *.
  change (whnf_core_step _ _ _ _ _ _ (start _ _ _)) with
    (whnf_core_step (checker_mode mode (S n) env ps) (S n) env ps false g (call ns i t)).
  unfold call in *. rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode n ps false g _).
  rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode (S n) ps false g _) in one. exact one.
Qed.

Lemma expand i w d j : find_decl (at_name ns i) env=Some (node ns a i w) ->
  outcome (calls ns w t) d j -> outcome (call ns i t) (S d) (next ns i j).
Proof.
  intros hit rest p [|m].
  - unfold next. destruct (hook _),j;reflexivity.
  - cbn [run_whnf_rounds]. rewrite (@first i w p hit). unfold next.
    destruct (hook _);[destruct (enter p f) eqn:h;cbn [blocked];now rewrite h|].
    assert (eq:run m (EApp (value ns a w) t)=run m (start a true (calls ns w t))).
    { destruct m;[reflexivity|]. cbn [run_whnf_rounds]. now rewrite PickRun.after. }
    destruct j;cbn [option_map blocked skip];destruct (enter p f);try reflexivity;
      exact (eq_trans eq (rest true m)).
Qed.

Definition works ds bs := forall i,i<length ds ->
  outcome (call ns i t) (nth i ds 0) (nth i bs None).

Lemma word_cost ds bs w :
  PickRun.works ns mode env ps g a f ds -> works ds bs -> below (length ds) w ->
  outcome (calls ns w t) (pay ds w) (offset ds bs w).
Proof.
  intros run_ok bare valid. induction valid as [|i u lt _ ih];[intros p m;reflexivity|].
  destruct u as [|r u].
  - cbn [pay]. rewrite Nat.add_0_r. exact (bare i lt).
  - exact (prepend (run_ok i lt (calls ns (r::u) t) ltac:(intros j;reflexivity)) ih).
Qed.

Lemma prefix gs : valid gs -> PickRead.visible ns a env gs -> works (scores gs) (marks ns gs).
Proof.
  induction gs as [|w xs ih];intros good see.
  - intros i lt. inversion lt.
  - destruct good as [small good],see as [old hit]. specialize (ih good old).
    intros i lt. rewrite scores_length in lt. cbn [length] in lt. cbn [scores marks].
    destruct (Nat.eq_dec i (length xs)) as [->|earlier].
    + rewrite !app_nth2,scores_length,size,Nat.sub_diag by (rewrite ?scores_length,?size;lia).
      apply (@expand (length xs) w _ _ hit).
      apply word_cost;[now apply PickRun.prefix|exact ih|now rewrite scores_length].
    + rewrite !app_nth1 by (rewrite ?scores_length,?size;lia). apply ih. rewrite scores_length;lia.
Qed.

Theorem exact gs w : PickRead.accept ns a env=Some gs -> below (length gs) w ->
  outcome (calls ns w t) (pay (scores gs) w) (offset (scores gs) (marks ns gs) w).
Proof.
  intros parsed vis. destruct (proj1 (@PickRead.slice ns a env gs) parsed) as (_ & _ & ok & see).
  apply word_cost;[now apply PickRun.prefix|now apply prefix|now rewrite scores_length].
Qed.

Theorem failure gs w k : PickRead.accept ns a env=Some gs -> below (length gs) w ->
  offset (scores gs) (marks ns gs) w=Some k ->
  whnf_method (checker_mode mode (S f) env ps) g (calls ns w t) =
   if (need (S k)<=?f) && (k<?whnf_round_limit mode)
   then Decline UnsupportedExpression else Decline OutOfFuel.
Proof.
  intros parsed small found. pose proof (@exact gs w parsed small false (whnf_round_limit mode)) as result.
  rewrite found,price in result. exact result.
Qed.
End Bare.

Print Assumptions size.
Print Assumptions price.
Print Assumptions prepend.
Print Assumptions first.
Print Assumptions expand.
Print Assumptions word_cost.
Print Assumptions prefix.
Print Assumptions exact.
Print Assumptions failure.
