(** Converse for beta/delta. The restriction only inspects applied
    constant heads reachable by beta/delta. A declaration elsewhere in
    the environment may be a recursor, as may a discarded argument. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence.
From Joint Require Import CallReader ArrowReader ArrowMachine ReadSubBeta ReadSubWhnf
  PrefixMatch PrefixMatchBridge PrefixMatchInst PrefixMatchStream RunHeadDelta RunHeadMachine.
From Joint Require Reopen ExecutableIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition inactive d :=
  match decl_kind_of d with DRecursor _ | DQuotient _ => False | _ => True end.

Definition mixed ds ps e z := raw e z \/ jump ds ps e z.

Definition passive ds ps e :=
  forall h, VRTClosure (mixed ds ps) e h -> forall n us x xs d,
    h = core_apps (EConst n us) (x::xs) -> find_decl n ds = Some d -> inactive d.

Lemma all_inactive ds ps e : Forall inactive ds -> passive ds ps e.
Proof.
  intros all h path n us x xs d shape find.
  exact (proj1 (Forall_forall _ _) all d (proj1 (lookup find))).
Qed.

Lemma mixed_raw ds ps e h : VRTClosure raw e h -> VRTClosure (mixed ds ps) e h.
Proof.
  induction 1 as [|x y _ ih step]; [constructor|exact (VRTC_tail ih (or_introl step))].
Qed.

Lemma after_raw ds ps e h :
  passive ds ps e -> VRTClosure raw e h -> passive ds ps h.
Proof.
  intros p r z s. exact (p z (VRTC_trans (mixed_raw ds ps r) s)).
Qed.

Lemma after_jump ds ps e h : passive ds ps e -> jump ds ps e h -> passive ds ps h.
Proof.
  intros p j z s. exact (p z (VRTC_head (or_intror j) s)).
Qed.

Definition valid_head d (e : expr) :=
  match e with EBVar i => i < d | EConst _ _ | ELam _ _ _ _ | EPi _ _ _ _ | ESort _ => True
    | _ => False end.

Lemma readable_head ps d e E : read ps d e = Some E ->
  forall args, valid_head d (fst (core_spine e args)).
Proof.
  revert E. induction e; intros E h args; cbn [read] in h; try discriminate; try exact I.
  - destruct (Nat.ltb_spec n d); [assumption|discriminate].
  - destruct (read ps d e1) as [f|]; [|discriminate]. exact (IHe1 _ eq_refl _).
Qed.

Definition settled e :=
  match core_spine e [] with (ELam _ _ _ _, _::_) => False | _ => True end.

Lemma settled_raw e : settled e -> forall y, ~raw e y.
Proof.
  intros q y step.
  destruct (raw_head step []) as (n & bi & A & b & xs & shape).
  unfold settled in q. rewrite shape in q. destruct xs; [|contradiction].
  pose proof (Reopen.spine_rebuild shape) as eq.
  change (ELam n bi A b = e) in eq. subst e. inversion step.
Qed.

Lemma passive_core ds ps d g fuel : slots g d -> forall e E y,
  passive ds ps e -> read ps d e = Some E -> core fuel ds ps g e = Accept y ->
  VRTClosure raw e y /\ settled y.
Proof.
  intro locals. induction fuel as [|f ih]; intros e E y p rd run; [discriminate|].
  pose proof (@readable_head ps d e E rd []) as heads.
  destruct (core_spine e []) as [h args] eqn:shape.
  pose proof (Reopen.spine_rebuild shape) as eq.
  change (core_apps h args = e) in eq.
  destruct args as [|x xs].
  - change (h = e) in eq. subst e. destruct h; try contradiction.
    + destruct (locals n heads) as [A slot]. rewrite (core_var ds ps f slot) in run.
      injection run as <-. split; [constructor|exact I].
    + rewrite expand_core in run. unfold whnf_core_step in run.
      destruct (check_level ps l); inversion run; split; [constructor|exact I].
    + rewrite expand_core in run. unfold whnf_core_step in run.
      destruct (get_constant ds ps n l); inversion run; split; [constructor|exact I].
    + injection run as <-. split; [constructor|exact I].
    + injection run as <-. split; [constructor|exact I].
  - subst e. destruct h; try contradiction.
    + destruct (locals n heads) as [A slot]. rewrite (core_neutral ds ps x xs f slot) in run.
      destruct f; [discriminate|]. injection run as <-. split; [exact VRTC_rfl|unfold settled;rewrite ExecutableIota.spine_apps;exact I].
    + destruct (ExecutableIota.app_shape (ESort l) x xs) as (fn & a & eq).
      change (core_apps (ESort l) (x::xs) = EApp fn a) in eq.
      rewrite expand_core,eq in run. unfold whnf_core_step in run. rewrite <-eq,shape in run.
      destruct f as [|f]; [discriminate|].
      change (whnf_core_method (checker (S f) ds ps) false g (ESort l))
        with (bind (check_level ps l) (fun _ => Accept (ESort l))) in run.
      destruct (check_level ps l); try discriminate.
      cbn [bind] in run. unfold core_reduce_quotient, core_reduce_recursor in run.
      rewrite shape in run. injection run as <-. split; [constructor|unfold settled;rewrite ExecutableIota.spine_apps;exact I].
    + destruct (ExecutableIota.app_shape (EConst n l) x xs) as (fn & a & eq).
      change (core_apps (EConst n l) (x::xs) = EApp fn a) in eq.
      rewrite expand_core,eq in run. unfold whnf_core_step in run. rewrite <-eq,shape in run.
      destruct f as [|f]; [discriminate|].
      change (whnf_core_method (checker (S f) ds ps) false g (EConst n l))
        with (bind (get_constant ds ps n l) (fun _ => Accept (EConst n l))) in run.
      destruct (get_constant ds ps n l) as [decl| |] eqn:found; try discriminate.
      destruct (proj1 (get_iff _ _ _ _ _) found) as [find _].
      specialize (p _ VRTC_rfl n l x xs decl eq_refl find). unfold inactive in p.
      cbn [bind] in run. unfold core_reduce_quotient, core_reduce_recursor in run.
      rewrite shape,find in run. destruct (decl_kind_of decl); try contradiction;
        injection run as <-; (split; [exact VRTC_rfl|unfold settled;rewrite ExecutableIota.spine_apps;exact I]).
    + rewrite apply_batch in run.
      destruct (@read_beta_batch ps d venv_empty 0 [] vpat_empty
        n b h1 h2 x xs E rd) as (Y & Z & out & _).
      destruct (batch n b h1 h2 x xs) as [z [step rest]].
      pose proof (VRTC_head step rest) as path.
      destruct (ih _ _ _ (after_raw p path) out run) as [tail done].
      exact (conj (VRTC_trans path tail) done).
    + destruct (ExecutableIota.app_shape (EPi n b h1 h2) x xs) as (fn & a & eq).
      change (core_apps (EPi n b h1 h2) (x::xs) = EApp fn a) in eq.
      rewrite expand_core,eq in run. unfold whnf_core_step in run. rewrite <-eq,shape in run.
      destruct f as [|f]; [discriminate|].
      change (whnf_core_method (checker (S f) ds ps) false g (EPi n b h1 h2))
        with (Accept (EPi n b h1 h2)) in run.
      cbn [bind] in run. unfold core_reduce_quotient, core_reduce_recursor in run.
      rewrite shape in run. injection run as <-. split; [constructor|unfold settled;rewrite ExecutableIota.spine_apps;exact I].
Qed.

Lemma unfolded_jump ds ps h z : core_unfold ds ps h = Accept (Some z) -> jump ds ps h z.
Proof.
  unfold core_unfold. destruct (core_spine h []) as [head xs] eqn:shape.
  pose proof (Reopen.spine_rebuild shape) as eq. change (core_apps head xs = h) in eq.
  destruct head; try discriminate. subst h.
  destruct (get_constant ds ps n l) as [d| |] eqn:ok; try discriminate.
  cbn [bind]. destruct (decl_kind_of d) eqn:kind; try discriminate;
    destruct (decl_value d) as [body|] eqn:val; try discriminate;
    injection 1 as <-; apply open_head; unfold core_unfold; cbn [core_spine];
    rewrite ok; cbn [bind]; now rewrite kind,val.
Qed.

Lemma native_cases h : core_reduce_native h = Accept None \/
    core_reduce_native h = Decline UnsupportedExpression.
Proof.
  destruct h; try (left; reflexivity). destruct h1; try (left; reflexivity).
  destruct l; [|left;reflexivity]. destruct h2; try (left; reflexivity).
  unfold core_reduce_native. destruct (_ || _); auto.
Qed.

Lemma round_cases ds ps f g e answer :
  core_nat_ready ds = false ->
  whnf_round_step (checker f ds ps) f ds ps g e = Accept answer ->
  exists h, core (S f) ds ps g e = Accept h /\ core_reduce_native h = Accept None /\
    match answer with WhnfDone y => h = y /\ core_unfold ds ps y = Accept None | WhnfContinue z => jump ds ps h z end.
Proof.
  intros no run. unfold whnf_round_step in run.
  destruct (whnf_core_step (checker f ds ps) f ds ps false g e) as [h| |] eqn:c;
    try discriminate. cbn [bind] in run.
  assert (na : core_reduce_nat (checker f ds ps) f ds g h = Accept None)
    by (rewrite core_reduce_nat_dispatch_equivalent; unfold core_reduce_nat_reference;
        now rewrite no).
  assert (last : core_reduce_native h = Accept None /\
    finish_whnf_unfold ds ps h = Accept answer).
  { destruct (native_cases h) as [hook|bad].
    - split; [exact hook|]. destruct h; try (rewrite hook in run; cbn [bind] in run;
        rewrite na in run; exact run).
      rewrite no,andb_false_r in run. exact run.
    - destruct h; try discriminate. now rewrite bad in run. }
  destruct last as [hook done]. exists h. split; [exact c|]. split; [assumption|].
  unfold finish_whnf_unfold in done. destruct (core_unfold ds ps h) as [[z|]| |] eqn:delta;
    try discriminate; injection done as <-; [exact (unfolded_jump delta)|auto].
Qed.

Theorem mixed_equal ds tr A ps d e y : chunks ds -> certified ds tr A ->
  VRTClosure (mixed ds ps) e y -> @preserves A ps d e y.
Proof.
  intros formed state. induction 1 as [|x y _ ih step].
  - exact (raw_equal state VRTC_rfl).
  - apply (compose ih). destruct step as [b|j].
    + exact (raw_equal state (VRTC_head b VRTC_rfl)).
    + exact (jump_equal formed state j).
Qed.

Definition observed ds ps e y rounds :=
  VRTClosure (mixed ds ps) e y /\ settled y /\ core_unfold ds ps y = Accept None /\
  forall n bi B b, y = ELam n bi B b -> exists r, r <= rounds /\ route ds ps e y r.

Theorem loop_reflect ds tr A ps d g k rounds :
  chunks ds -> certified ds tr A -> slots g d ->
  forall e X y, passive ds ps e -> read ps d e = Some X ->
  whnf_loop rounds (checker k ds ps) k ds ps g e = Accept y ->
  observed ds ps e y rounds.
Proof.
  intros formed state local. induction rounds as [|r ih]; intros e X y p rd ok; [discriminate|].
  unfold whnf_loop in ok. cbn [run_whnf_rounds] in ok.
  destruct (whnf_round_step (checker k ds ps) k ds ps g e) as [answer| |] eqn:stage;
    try discriminate.
  destruct (round_cases (no_nat formed) stage) as (h & run & hook & last).
  destruct (passive_core local p rd run) as [beta nf].
  pose proof (mixed_raw ds ps beta) as base.
  destruct answer as [z|z].
  - injection ok as ->. destruct last as [-> done].
    split; [exact base|]. split; [exact nf|]. split; [exact done|].
    intros n bi B b eq. subst y. exists 1. split; [lia|now apply finish].
  - pose proof (VRTC_tail base (or_intror last : mixed ds ps h z)) as first.
    destruct (@mixed_equal ds tr A ps d e z formed state first X rd) as [Z [rz _]].
    destruct (ih _ _ _ (after_jump (after_raw p beta) last) rz ok) as (tail & q & done & routes).
    split; [exact (VRTC_trans first tail)|]. split; [exact q|]. split; [exact done|].
    intros n bi B b eq. destruct (routes n bi B b eq) as [j [bound path]].
    exists (S j). split; [lia|exact (more beta last hook path)].
Qed.

Theorem public_reflect ds tr A ps d g fuel e X y :
  chunks ds -> certified ds tr A -> slots g d ->
  passive ds ps e -> read ps d e = Some X -> whnf fuel ds ps g e = Accept y ->
  observed ds ps e y (whnf_round_limit NormalReduction).
Proof.
  intros formed state local p rd ok. destruct fuel as [|k]; [discriminate|].
  unfold whnf in ok. rewrite (read_supported rd ds) in ok.
  exact (@loop_reflect ds tr A ps d g k _ formed state local e X y p rd ok).
Qed.

(** Successful public calls, including those returning a neutral, have a
    typed equation and a readable result with no further beta or delta. *)
Theorem public_sound ds tr A ps d g fuel e X y :
  chunks ds -> certified ds tr A -> slots g d ->
  passive ds ps e -> read ps d e = Some X -> whnf fuel ds ps g e = Accept y ->
  core_unfold ds ps y = Accept None /\
  exists Y, read ps d y = Some Y /\ forall G,
    VWHNF A (length ps) vpat_empty G Y /\
    forall T, VCtxWF A (length ps) G -> VHasType A (length ps) G X T ->
      VIsDefEq A (length ps) G X Y T.
Proof.
  intros formed state local p rd ok.
  destruct (public_reflect formed state local p rd ok) as (path & nf & done & _).
  destruct (@mixed_equal ds tr A ps d e y formed state path X rd) as [Y [out eq]].
  split; [exact done|]. exists Y. split; [exact out|].
  intro G. split; [|exact (eq G)].
  exact (proj2 (@read_normal_iff ps d A (length ps) G y Y out) (settled_raw nf)).
Qed.

Theorem lambda_iff ds tr A ps d g e X n bi B b :
  chunks ds -> certified ds tr A -> slots g d ->
  passive ds ps e -> read ps d e = Some X ->
  ((exists fuel, whnf fuel ds ps g e = Accept (ELam n bi B b)) <->
   exists r, r <= whnf_round_limit NormalReduction /\ route ds ps e (ELam n bi B b) r).
Proof.
  intros formed state local p rd. split.
  - intros [f ok]. destruct (public_reflect formed state local p rd ok) as (_ & _ & _ & paths).
    exact (paths _ _ _ _ eq_refl).
  - intros (r & bound & path). destruct (public_cost formed rd path) as [m cost].
    exists m. rewrite cost,(proj2 (Nat.leb_le _ _) bound), Nat.leb_refl. reflexivity.
Qed.

(** A passive success certifies the same answer even in contexts with
    local definitions, including at every larger fuel. *)
Theorem lambda_transfer ds tr A ps d g e X fuel n bi B b :
  chunks ds -> certified ds tr A -> slots g d ->
  passive ds ps e -> read ps d e = Some X ->
  whnf fuel ds ps g e = Accept (ELam n bi B b) ->
  exists m, m <= fuel /\ forall g' f, whnf f ds ps g' e =
    if m <=? f then Accept (ELam n bi B b) else Decline OutOfFuel.
Proof.
  intros formed state local p rd ok.
  destruct (public_reflect formed state local p rd ok) as (_ & _ & _ & paths).
  destruct (paths _ _ _ _ eq_refl) as (r & bound & path).
  destruct (public_cost formed rd path) as [m cost].
  rewrite (proj2 (Nat.leb_le _ _) bound) in cost. cbn [andb] in cost.
  exists m. split; [|exact cost]. rewrite cost in ok.
  destruct (Nat.leb_spec m fuel); [assumption|discriminate].
Qed.
Print Assumptions all_inactive.
Print Assumptions mixed_raw.
Print Assumptions after_raw.
Print Assumptions after_jump.
Print Assumptions readable_head.
Print Assumptions settled_raw.
Print Assumptions passive_core.
Print Assumptions unfolded_jump.
Print Assumptions native_cases.
Print Assumptions round_cases.
Print Assumptions mixed_equal.
Print Assumptions loop_reflect.
Print Assumptions public_reflect.
Print Assumptions public_sound.
Print Assumptions lambda_iff.
Print Assumptions lambda_transfer.
