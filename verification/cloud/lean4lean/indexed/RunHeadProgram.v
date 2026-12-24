(** Insert any finite number of calls to a single admitted identity in
    front of an arbitrary arrow-tree program. This is public execution
    on readable code. The application typing of the wrapper is separate. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping PatternConfluence.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader ArrowMachine
  RunHeadChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition need n := match n with 0 => 1 | S _ => 2 end.

Lemma enter e g k :
  whnf_round_step (checker k ds []) k ds [] g (app e) =
  if 1 <=? k then Accept (WhnfContinue (redex e)) else Decline OutOfFuel.
Proof. destruct k, e; reflexivity. Qed.

Lemma reenter e g k :
  whnf_round_step (checker k ds []) k ds [] g (redex (app e)) =
  if 2 <=? k then Accept (WhnfContinue (redex e)) else Decline OutOfFuel.
Proof. destruct k as [|[|k]], e; reflexivity. Qed.

Lemma exit_loop rounds g k e : program g e ->
  whnf_loop (S rounds) (checker k ds []) k ds [] g (redex e) = core k ds [] g e.
Proof.
  intro code.
  assert (prefix : whnf_core_step (checker k ds []) k ds [] false g (redex e) = core k ds [] g e)
    by (destruct k; reflexivity).
  destruct (@core_sound ds [] g k _ code) as [c|(y & c & _ & q)]; rewrite c in prefix |- *.
  - unfold whnf_loop. apply run_whnf_rounds_decline. unfold whnf_round_step. now rewrite prefix.
  - unfold whnf_loop. cbn [run_whnf_rounds]. now rewrite (quiet_finish q prefix).
Qed.

Lemma passes e g k n : program g e -> forall rounds,
  whnf_loop rounds (checker k ds []) k ds [] g (redex (wrap n e)) =
    if (n <? rounds) && (need n <=? k) then core k ds [] g e else Decline OutOfFuel.
Proof.
  intro code. induction n as [|n ih]; intros [|r]; try reflexivity.
  - cbn [wrap]. rewrite (exit_loop r k code). destruct k; reflexivity.
  - unfold whnf_loop. cbn [run_whnf_rounds wrap]. rewrite reenter.
    destruct k as [|[|k]]; try rewrite andb_false_r; try reflexivity.
    cbn [bind Nat.leb]. unfold whnf_loop in ih. rewrite ih. destruct n; reflexivity.
Qed.

Lemma supported_wrap ds' e : core_supported ds' e = true ->
  forall n, core_supported ds' (wrap n e) = true.
Proof.
  intro ok. induction n as [|n ih]; [exact ok|].
  change (true && core_supported ds' (wrap n e) = true). exact ih.
Qed.

Theorem wrap_loop rounds g k e n : program g e ->
  whnf_loop rounds (checker k ds []) k ds [] g (wrap (S n) e) =
    if (S n <? rounds) && (need n <=? k) then core k ds [] g e else Decline OutOfFuel.
Proof.
  intros code. destruct rounds as [|r]; [reflexivity|].
  unfold whnf_loop. cbn [run_whnf_rounds wrap]. rewrite enter.
  destruct k as [|k].
  - destruct n; rewrite andb_false_r; reflexivity.
  - exact (passes (S k) n code r).
Qed.

(** Every positive prefix below the cap charges one extra unit of
    public depth, plus a minimum total depth of three at two or more
    calls. At the cap no depth works, including for a halting program. *)
Theorem wrap_cost g fuel e n :
  program g e -> core_supported ds e = true ->
  whnf fuel ds [] g (wrap (S n) e) =
    if (S n <? normal_whnf_rounds) && (need n <? fuel)
    then whnf (pred fuel) ds [] g e else Decline OutOfFuel.
Proof.
  intros code ok. destruct fuel as [|k].
  - change (Decline OutOfFuel = if (S n <? normal_whnf_rounds) && false
      then whnf 0 ds [] g e else Decline OutOfFuel).
    now rewrite andb_false_r.
  - rewrite (public_core [] (pred (S k)) code ok).
    unfold whnf. rewrite (supported_wrap ok (S n)).
    exact (wrap_loop normal_whnf_rounds k n code).
Qed.

Theorem wrap_result g e y n :
  program g e -> core_supported ds e = true ->
  ((exists fuel, whnf fuel ds [] g (wrap n e) = Accept y) <->
   n < normal_whnf_rounds /\ exists fuel, whnf fuel ds [] g e = Accept y).
Proof.
  intros code ok. destruct n as [|n].
  - split; [intro a;split;[exact (Nat.lt_0_succ _)|exact a]|intros [_ a];exact a].
  - split.
    + intros [f yes]. rewrite (wrap_cost f n code ok) in yes.
      destruct (S n <? normal_whnf_rounds) eqn:l; [|discriminate].
      destruct (need n <? f); [|discriminate]. split; [now apply Nat.ltb_lt|].
      exists (pred f). exact yes.
    + intros [bound hit].
      destruct (proj1 (public_result [] y code ok) hit) as [r nf].
      destruct (count_path r) as [m path].
      exists (S (m+2)). rewrite (wrap_cost _ n code ok), (proj2 (Nat.ltb_lt _ _) bound).
      assert (room : need n < S (m+2)) by (destruct n; cbn [need]; lia).
      rewrite (proj2 (Nat.ltb_lt _ _) room). cbn [andb Nat.pred].
      rewrite (public_core [] _ code ok). exact (core_complete ds [] code path nf (le_n _)).
Qed.

Theorem wrap_halting g k p q t n :
  slots g k -> Arrows.scoped k t -> reads [] k p q ->
  ((exists fuel y, whnf fuel ds [] g (wrap n (emit p t)) = Accept y) <->
    n < normal_whnf_rounds /\ wh_halts (forget t)).
Proof.
  intros local sc rd.
  assert (code : program g (emit p t)) by (exists k,p,t;auto).
  pose proof (read_supported (emit_read rd sc) ds) as ok.
  rewrite <- (halting ds local sc rd). split.
  - intros (fuel & y & yes).
    destruct (proj1 (wrap_result y n code ok) (ex_intro _ fuel yes)) as [b [f hit]].
    split; [exact b|now exists f,y].
  - intros (b & f & y & hit).
    destruct (proj2 (wrap_result y n code ok) (conj b (ex_intro _ f hit))) as [fuel yes].
    now exists fuel,y.
Qed.

Theorem wrap_image g k p q t n y :
  slots g k -> Arrows.scoped k t -> reads [] k p q ->
  ((exists fuel, whnf fuel ds [] g (wrap n (emit p t)) = Accept y) <->
   n < normal_whnf_rounds /\ exists u, VRTClosure labelled_wh t u /\ y = emit p u /\
      forall v, ~wh_step (forget u) v).
Proof.
  intros local sc rd. assert (code : program g (emit p t)) by (exists k,p,t;auto).
  rewrite (wrap_result y n code (read_supported (emit_read rd sc) ds)).
  now rewrite (result_image ds y local sc rd).
Qed.

Definition depth n := match n with 0 => 0 | S k => need k end.

Theorem budget n rounds g k :
  whnf_loop rounds (checker k ds []) k ds [] g (chain n) =
  if (n <? rounds) && (depth n <=? k) then Accept leaf else Decline OutOfFuel.
Proof.
  destruct n as [|n]; [destruct rounds; reflexivity|].
  assert (pg : program g leaf).
  { exists 0,(fun _ => P),(lam (Arrows.leaf 0) (var 0)).
    split; [intros i bad;inversion bad|]. split; [exact (Nat.lt_0_succ _)|reflexivity]. }
  unfold chain. rewrite (wrap_loop rounds k n pg).
  destruct k as [|k]; [destruct n; rewrite !andb_false_r|]; reflexivity.
Qed.

Theorem chain_cost n g fuel :
  whnf fuel ds [] g (chain n) =
  if (n <? normal_whnf_rounds) && (depth n <? fuel) then Accept leaf else Decline OutOfFuel.
Proof.
  destruct fuel as [|k].
  - change (Decline OutOfFuel =
      if (n <? normal_whnf_rounds) && false then Accept leaf else Decline OutOfFuel).
    now rewrite andb_false_r.
  - destruct chain_typed as [A [_ all]]. destruct (all n) as [_ [X [Y [T [src _]]]]].
    unfold whnf. rewrite (read_supported src ds). apply budget.
Qed.

(** No amount of extra public depth recovers this typed example. One
    extra loop iteration does, with predecessor depth just two. *)
Theorem cap g fuel :
  whnf fuel ds [] g (chain normal_whnf_rounds) = Decline OutOfFuel /\
  whnf_loop (S normal_whnf_rounds) (checker 2 ds []) 2 ds [] g
    (chain normal_whnf_rounds) = Accept leaf.
Proof.
  split.
  - rewrite chain_cost, Nat.ltb_irrefl. reflexivity.
  - rewrite budget, (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)). reflexivity.
Qed.

Print Assumptions budget.
Print Assumptions chain_cost.
Print Assumptions cap.
Print Assumptions enter.
Print Assumptions reenter.
Print Assumptions exit_loop.
Print Assumptions passes.
Print Assumptions supported_wrap.
Print Assumptions wrap_loop.
Print Assumptions wrap_cost.
Print Assumptions wrap_result.
Print Assumptions wrap_halting.
Print Assumptions wrap_image.
