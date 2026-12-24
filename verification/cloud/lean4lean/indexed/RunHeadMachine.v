(** Public whnf on mixed beta/delta routes. The predecessor fuel is
    reset, not consumed across rounds. The independent round cap can
    therefore prevent success even for a path of very shallow rounds. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping PatternConfluence.
From Joint Require Import CallReader ArrowReader ArrowMachine ReadSubWhnf ReadSubBeta
  PrefixMatchReplay PrefixMatchAlias PrefixMatchInst PrefixMatchStream PrefixMatchDelta
  RunHeadDelta.
From Joint Require ExecutableIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma no_nat ds : chunks ds -> core_nat_ready ds = false.
Proof.
  assert (H : chunks ds ->
    match find_decl core_nat_name ds with
    | Some d => match decl_kind_of d with DInductive _ => False | _ => True end
    | None => True end).
  { induction 1 as [|f ds _ ih|ds s n ps ty e _ ih].
    - exact I.
    - destruct f as [[]|]; exact ih.
    - cbn [find_decl]. destruct (name_eqb _ _); [destruct s; exact I|exact ih]. }
  intro formed. specialize (H formed). unfold core_nat_ready.
  destruct (find_decl core_nat_name ds) as [d|]; [destruct (decl_kind_of d)|];
    try contradiction; reflexivity.
Qed.

Lemma core_jump ds ps h z : jump ds ps h z ->
  (forall y, ~raw h y) /\ exists extra, extra <= 1 /\ forall g fuel,
    core fuel ds ps g h = if fuel <=? extra then Decline OutOfFuel else Accept h.
Proof.
  intros [n us xs b op]. split.
  - intros y step. destruct (raw_head step []) as (q & bi & T & B & ys & bad).
    rewrite ExecutableIota.spine_apps in bad. discriminate.
  - destruct (raw_delta op) as (d & v & ok & clear_d & _).
    assert (c : forall g f, core (S f) ds ps g (EConst n us) = Accept (EConst n us)).
    { intros. rewrite expand_core. unfold whnf_core_step. now rewrite ok. }
    destruct xs as [|x xs].
    + exists 0. split; [lia|]. intros g [|f]; [reflexivity|apply c].
    + exists 1. split; [lia|]. intros g [|f]; [reflexivity|].
      destruct (ExecutableIota.app_shape (EConst n us) x xs) as (fn & a & eq).
      change (core_apps (EConst n us) (x::xs) = EApp fn a) in eq.
      rewrite expand_core,eq. unfold whnf_core_step.
      rewrite <-eq,ExecutableIota.spine_apps,app_nil_r.
      destruct f as [|k]; [reflexivity|]. cbn [core_spine].
      specialize (c g k). unfold core in c. rewrite c. cbn [bind].
      unfold core_reduce_quotient, core_reduce_recursor.
      rewrite ExecutableIota.spine_apps,app_nil_r. cbn [core_spine].
      destruct (proj1 (get_iff _ _ _ _ _) ok) as [find _]. rewrite find.
      unfold transparent in clear_d. destruct (decl_kind_of d); try contradiction; reflexivity.
Qed.

Lemma continue_jump ds ps h z :
  core_nat_ready ds = false -> jump ds ps h z -> core_reduce_native h = Accept None ->
  forall rec f g e, whnf_core_step rec f ds ps false g e = Accept h ->
    whnf_round_step rec f ds ps g e = Accept (WhnfContinue z).
Proof.
  intros no [n us xs b op] hook rec f g e c.
  assert (endround : finish_whnf_unfold ds ps (core_apps (EConst n us) xs) =
      Accept (WhnfContinue (core_apps b xs))).
  { destruct (raw_delta op) as (d & v & ok & clear_d & val & ->).
    unfold finish_whnf_unfold,core_unfold. rewrite ExecutableIota.spine_apps,app_nil_r.
    cbn [core_spine]. rewrite ok. cbn [bind]. unfold transparent in clear_d.
    destruct (decl_kind_of d); try contradiction; now rewrite val. }
  unfold whnf_round_step. rewrite c. cbn [bind].
  destruct xs as [|x xs].
  - cbn [core_apps fold_left]. rewrite no. destruct (name_eqb n core_zero_name); exact endround.
  - destruct (ExecutableIota.app_shape (EConst n us) x xs) as (fn & a & eq).
    change (core_apps (EConst n us) (x::xs) = EApp fn a) in eq.
    rewrite eq in hook,endround |- *. rewrite hook. cbn [bind].
    rewrite core_reduce_nat_dispatch_equivalent. unfold core_reduce_nat_reference.
    rewrite no. exact endround.
Qed.

Lemma round_cost ds ps e h extra answer :
  VRTClosure raw e h -> (forall y, ~raw h y) ->
  (forall g fuel, core fuel ds ps g h =
    if fuel <=? extra then Decline OutOfFuel else Accept h) ->
  (forall rec f g, whnf_core_step rec f ds ps false g e = Accept h ->
    whnf_round_step rec f ds ps g e = Accept answer) ->
  exists m, forall g k, whnf_round_step (checker k ds ps) k ds ps g e =
    if m <=? k then Accept answer else Decline OutOfFuel.
Proof.
  intros path nf act ok. destruct (count_path path) as [n c].
  destruct (batch_cost c nf) as [b [_ cost]]. exists (b+extra).
  intros g k. specialize (cost ds ps g (S k)). rewrite act,expand_core in cost.
  destruct (Nat.leb_spec (S k-b) extra), (Nat.leb_spec (b+extra) k);
    try lia; [unfold whnf_round_step;now rewrite cost|now apply ok].
Qed.

(** The two budgets are independent. A maximum of per-round depths
    suffices and every smaller depth fails, for any round allowance. *)
Theorem route_cost ds ps e y r :
  core_nat_ready ds = false -> route ds ps e y r ->
  exists depth, forall rounds g k,
    whnf_loop rounds (checker k ds ps) k ds ps g e =
      if (r <=? rounds) && (depth <=? k) then Accept y else Decline OutOfFuel.
Proof.
  intros no path. induction path as [e n bi A b path|e h z y r path j hook _ ih].
  - assert (q : quiet (ELam n bi A b)) by (left; do 4 eexists; reflexivity).
    destruct (@round_cost ds ps e _ 0 _ path (quiet_normal q)
      (fun g fuel => ltac:(destruct fuel; reflexivity))
      (fun rec f g => @quiet_finish ds ps rec f g e _ q)) as [m cost].
    exists m. intros [|rounds] g k; [reflexivity|].
    unfold whnf_loop. cbn [run_whnf_rounds]. rewrite cost.
    destruct (m <=? k); reflexivity.
  - destruct (core_jump j) as [nf [extra [_ act]]].
    destruct (round_cost path nf act (fun rec f g => @continue_jump ds ps h z no j hook rec f g e))
      as [m cost]. destruct ih as [d tail].
    exists (Nat.max m d). intros [|rounds] g k; [reflexivity|].
    unfold whnf_loop. cbn [run_whnf_rounds]. rewrite cost.
    destruct (Nat.leb_spec m k); cbn [bind].
    + unfold whnf_loop in tail. rewrite tail.
      change ((if (r <=? rounds) && (d <=? k) then Accept y else Decline OutOfFuel) =
              (if (r <=? rounds) && (Nat.max m d <=? k) then Accept y else Decline OutOfFuel)).
      destruct (Nat.leb_spec d k), (Nat.leb_spec (Nat.max m d) k); try lia; reflexivity.
    + destruct (Nat.leb_spec (Nat.max m d) k); [lia|]. now rewrite andb_false_r.
Qed.

Theorem public_cost ds ps e y r d X :
  chunks ds -> read ps d e = Some X -> route ds ps e y r ->
  exists fuel0, forall g fuel, whnf fuel ds ps g e =
    if (r <=? whnf_round_limit NormalReduction) && (fuel0 <=? fuel)
    then Accept y else Decline OutOfFuel.
Proof.
  intros formed h path. destruct (route_cost (no_nat formed) path) as [k cost].
  exists (S k). intros g [|f].
  - rewrite (eq_refl : (S k <=? 0) = false),andb_false_r. reflexivity.
  - unfold whnf. rewrite (read_supported h ds). apply cost.
Qed.

Print Assumptions no_nat.
Print Assumptions core_jump.
Print Assumptions continue_jump.
Print Assumptions round_cost.
Print Assumptions route_cost.
Print Assumptions public_cost.
