(** Exact evaluation for all modes and fuels. The first assumption,
    if any, halts on the entire residual word. Nothing in that word's
    argument is weak-head evaluated. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ComposeStep ComposeImage ArrowMachine PickTable NeutralRead NeutralCost.
From Joint Require PickRun PolicyLocal PolicyHead ComposeRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma glue ns u w x : calls ns (u++w) x=calls ns u (calls ns w x).
Proof. induction u;[reflexivity|]. cbn [List.app calls]. now rewrite IHu. Qed.

Definition result_at ns env ps g x d r m f :=
  match r with
  | []=>ComposeImage.answer env ps g x d m f
  | _::_=>if (ComposeImage.need (S d)<=?f) && (d<?m) then Accept (calls ns r x) else Decline OutOfFuel
  end.
Section Run.
Variables (ns:list name) (a:Arrows.tree) (env:environment)
  (mode:reduction_mode) (ps:list name) (g:context) (f:nat).
Local Abbreviation step := (PolicyLocal.step mode env ps g f).
Local Abbreviation run m := (run_whnf_rounds m step).

Lemma first i t p : PickRun.safe ns t -> find_decl (at_name ns i) env=Some (ax ns a i) ->
  step (start a p (call ns i t))=
    if enter p f then Accept (WhnfDone (call ns i t)) else Decline OutOfFuel.
Proof.
  intros no hit. destruct f as [|n];[destruct p;reflexivity|].
  pose proof (@PolicyHead.call env (at_name ns i) assumption _ (EBVar 0) hit mode n ps g t (no i)) as one.
  destruct p;[|exact one]. destruct n as [|n];[reflexivity|].
  unfold PolicyLocal.step,whnf_round_step in *.
  change (whnf_core_step _ _ _ _ _ _ (start _ _ _)) with
    (whnf_core_step (checker_mode mode (S n) env ps) (S n) env ps false g (call ns i t)).
  unfold call. rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode n ps false g _).
  rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode (S n) ps false g _) in one. exact one.
Qed.

Lemma steps w d r x : path ns a env w d r -> PickRun.safe ns x ->
  leads mode env ps g a f (calls ns w x) d (calls ns r x).
Proof.
  intros route no. induction route as [|i w hit|i w u d r hit ok route ih];try (intros p m;reflexivity).
  intros p [|m];[reflexivity|]. cbn [calls run_whnf_rounds].
  rewrite (@PickRun.first ns mode env ps g a f i u _ p (PickRun.outer w no) hit).
  cbn [skip]. destruct (enter p f);[|reflexivity].
  change (run m (EApp (value ns a u) (calls ns w x))=skip mode env ps g a f d true m (calls ns r x)).
  rewrite <-ih,glue. destruct m;[reflexivity|]. cbn [run_whnf_rounds]. now rewrite PickRun.after.
Qed.

Lemma last w d i u : path ns a env w d (i::u) ->
  find_decl (at_name ns i) env=Some (ax ns a i).
Proof.
  intro route. remember (i::u) as r. induction route;[discriminate|congruence|auto].
Qed.

Lemma stop i x d m : PickRun.safe ns x -> find_decl (at_name ns i) env=Some (ax ns a i) ->
  skip mode env ps g a f d false m (call ns i x)=
    if (ComposeImage.need (S d)<=?f) && (d<?m) then Accept (call ns i x) else Decline OutOfFuel.
Proof.
  intros no hit. destruct d as [|k].
  - destruct m;[now rewrite andb_false_r|]. cbn [skip run_whnf_rounds].
    rewrite (@first i x false no hit).
    destruct f;reflexivity.
  - rewrite ComposeRun.exact. destruct (Nat.ltb_spec (S k) m) as [lt|ge];[|now rewrite !andb_false_r].
    destruct (m-S k) as [|r] eqn:price;[lia|]. cbn [run_whnf_rounds].
    rewrite (@first i x true no hit). destruct k;destruct f as [|[|n]];reflexivity.
Qed.

Theorem evaluate w d r x m : path ns a env w d r -> program g x ->
  run m (calls ns w x)=result_at ns env ps g x d r m f.
Proof.
  intros route pg. pose proof (PickRun.local ns pg) as no.
  change (run m (start a false (calls ns w x))=result_at ns env ps g x d r m f).
  rewrite (@steps w d r x route no false m).
  destruct r as [|i u].
  - exact (@ComposeImage.skipped mode env ps g a x m f d pg).
  - exact (@stop i _ d m (PickRun.outer u no) (@last w d i u route)).
Qed.
End Run.

Theorem method ns a env xs w d r mode ps g x f :
  accept ns a env=Some xs -> below (length xs) w ->
  plan (costs xs) w=(d,r) -> program g x ->
  whnf_method (checker_mode mode (S f) env ps) g (calls ns w x)=
    result_at ns env ps g x d r (whnf_round_limit mode) f.
Proof.
  intros read valid plan' pg.
  exact (@evaluate ns a env mode ps g f w d r x _ (NeutralCost.exact read valid plan') pg).
Qed.
Theorem public ns a env xs w d r ps g t f :
  accept ns a env=Some xs -> below (length xs) w ->
  plan (costs xs) w=(d,r) -> program g (body t) ->
  whnf (S f) env ps g (calls ns w (body t))=
    result_at ns env ps g (body t) d r normal_whnf_rounds f.
Proof.
  intros read valid plan' pg. unfold whnf. rewrite PickRun.supported.
  exact (@method ns a env xs w d r NormalReduction ps g _ f read valid plan' pg).
Qed.

Print Assumptions glue.
Print Assumptions first.
Print Assumptions steps.
Print Assumptions last.
Print Assumptions stop.
Print Assumptions evaluate.
Print Assumptions method.
Print Assumptions public.
