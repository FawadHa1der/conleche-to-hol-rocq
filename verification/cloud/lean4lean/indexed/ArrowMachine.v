(** Public LeanPort whnf on open, labelled lambda terms. Variables
    in the program must occupy assumption slots. The checker environment
    and annotations need no logical soundness hypothesis. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Scope WeakHead LabelledProgram CallReader ArrowReader.
From Joint Require Reopen ExecutableIota Reduction Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition quiet e :=
  (exists n bi A b, e = ELam n bi A b) \/
  (exists i xs, core_spine e [] = (EBVar i,xs)).
Definition slots g k := forall i, i < k ->
  exists A, nth_error (bound_context g) i = Some (Build_binding A None).
Definition program g e := exists k p t,
  slots g k /\ Arrows.scoped k t /\ e = emit p t.

Lemma labelled_scope t u : labelled_wh t u ->
  forall k, Arrows.scoped k t -> Arrows.scoped k u.
Proof.
  intros h k sc. apply (proj1 (scoped_label (fun _ => tt) u k)).
  assert (a : Arrows.step (forget t) (forget u)).
  { pose proof (forget_wh h) as r. clear -r. induction r; now constructor. }
  apply (Scope.scoped_step a). apply scoped_label. exact sc.
Qed.

Lemma progress_scope g e y : program g e -> VRTClosure raw e y -> program g y.
Proof.
  intros (k & p & t & sg & sc & ->) r.
  destruct (proj1 (raw_image p t y) r) as [u [h ->]].
  exists k,p,u. split; [exact sg|]. split; [|reflexivity].
  clear r. induction h; [exact sc|]. eapply labelled_scope; eassumption.
Qed.

Lemma shape p t k : Arrows.scoped k t -> forall args,
  (exists i xs, i < k /\ core_spine (emit p t) args = (EBVar i,xs)) \/
  (exists n bi A b xs, core_spine (emit p t) args = (ELam n bi A b,xs)).
Proof.
  induction t; intros sc args.
  - left. exists i,args. exact (conj sc eq_refl).
  - right. do 5 eexists. reflexivity.
  - exact (IHt1 (proj1 sc) (emit p t2::args)).
Qed.

Lemma raw_head e y : raw e y -> forall args,
  exists n bi A b xs, core_spine e args = (ELam n bi A b,xs).
Proof.
  induction 1; intros args; [do 5 eexists; reflexivity|apply IHraw].
Qed.

Lemma quiet_normal e : quiet e -> forall y, ~raw e y.
Proof.
  intros [(n & bi & A & b & ->)|(i & xs & s)] y h; [inversion h|].
  destruct (raw_head h []) as (n & bi & A & b & zs & eq). congruence.
Qed.

Lemma raw_det e x y : raw e x -> raw e y -> x = y.
Proof.
  intro h. revert y. induction h; intros y r; inversion r; subst; try reflexivity.
  - match goal with a : raw (ELam _ _ _ _) _ |- _ => inversion a end.
  - inversion h.
  - f_equal; auto.
Qed.

Definition core fuel env ps g e :=
  whnf_core_method (checker fuel env ps) false g e.

Lemma expand_core fuel env ps g e :
  core (S fuel) env ps g e = whnf_core_step (checker fuel env ps) fuel env ps false g e.
Proof. reflexivity. Qed.

Lemma apply_batch env ps g n bi A b x xs fuel :
  core (S fuel) env ps g (core_apps (ELam n bi A b) (x::xs)) =
  core fuel env ps g (core_beta (ELam n bi A b) (x::xs)).
Proof.
  destruct (ExecutableIota.app_shape (ELam n bi A b) x xs) as (f & z & h).
  change (core_apps (ELam n bi A b) (x::xs) = EApp f z) in h.
  rewrite expand_core,h. unfold whnf_core_step. rewrite <-h,ExecutableIota.spine_apps,app_nil_r.
  destruct fuel; reflexivity.
Qed.

Lemma core_var env ps g i A fuel :
  nth_error (bound_context g) i = Some (Build_binding A None) ->
  core (S fuel) env ps g (EBVar i) = Accept (EBVar i).
Proof. intro h. rewrite expand_core. unfold whnf_core_step. now rewrite h. Qed.

Lemma core_neutral env ps g i A x xs fuel :
  nth_error (bound_context g) i = Some (Build_binding A None) ->
  core (S fuel) env ps g (core_apps (EBVar i) (x::xs)) =
  match fuel with
  | 0 => Decline OutOfFuel
  | S _ => Accept (core_apps (EBVar i) (x::xs))
  end.
Proof.
  intro slot. destruct (ExecutableIota.app_shape (EBVar i) x xs) as (f & z & h).
  change (core_apps (EBVar i) (x::xs) = EApp f z) in h.
  rewrite expand_core,h. unfold whnf_core_step. rewrite <-h,ExecutableIota.spine_apps,app_nil_r.
  destruct fuel as [|n]; [reflexivity|]. cbn [core_spine].
  pose proof (core_var env ps n slot) as v. unfold core in v. rewrite v.
  cbn [bind]. unfold core_reduce_quotient,core_reduce_recursor.
  rewrite ExecutableIota.spine_apps,app_nil_r. reflexivity.
Qed.

Definition answer g e := quiet e /\
  forall env ps n, (core (S n) env ps g e = Accept e \/
       core (S n) env ps g e = Decline OutOfFuel) /\
       core (S (S n)) env ps g e = Accept e.
Definition advance g e := exists z z', raw e z /\ VRTClosure raw z z' /\
  forall env ps n, core (S n) env ps g e = core n env ps g z'.

Theorem classify_core g e : program g e -> answer g e \/ advance g e.
Proof.
  intros (k & p & t & sg & sc & ->).
  destruct (@shape p t k sc []) as [(i & xs & lt & h)|(n & bi & A & b & xs & h)].
  - left. split; [right;now exists i,xs|].
    destruct (sg i lt) as [A slot].
    pose proof (Reopen.spine_rebuild h) as r.
    change (core_apps (EBVar i) xs = emit p t) in r. rewrite <- r.
    intros env ps f. destruct xs as [|x xs].
    + split; [left|]; apply core_var with (A:=A); exact slot.
    + rewrite (core_neutral env ps x xs f slot), (core_neutral env ps x xs (S f) slot).
      destruct f; tauto.
  - pose proof (Reopen.spine_rebuild h) as r.
    change (core_apps (ELam n bi A b) xs = emit p t) in r. rewrite <- r.
    destruct xs as [|x xs].
    + left. split; [left; do 4 eexists; reflexivity|].
      intros. split; [left|]; reflexivity.
    + right. destruct (batch n bi A b x xs) as [z [first rest]].
      exists z,(core_beta (ELam n bi A b) (x::xs)).
      split; [exact first|]. split; [exact rest|]. intros. apply apply_batch.
Qed.

Theorem core_sound env ps g fuel : forall e, program g e ->
  core fuel env ps g e = Decline OutOfFuel \/
  exists y, core fuel env ps g e = Accept y /\ VRTClosure raw e y /\ quiet y.
Proof.
  induction fuel as [|n ih]; intros e h; [left;reflexivity|].
  destruct (classify_core h) as [[q out]|(z & z' & a & b & step)].
  - destruct (proj1 (out env ps n)) as [yes|no]; [|now left].
    right. exists e. exact (conj yes (conj VRTC_rfl q)).
  - pose proof (VRTC_head a b) as path. rewrite step.
    destruct (ih _ (progress_scope h path)) as [no|(y & yes & r & q)]; [now left|].
    right. exists y. exact (conj yes (conj (VRTC_trans path r) q)).
Qed.


Lemma quiet_finish env ps rec fuel g e y :
  quiet y -> whnf_core_step rec fuel env ps false g e = Accept y ->
  whnf_round_step rec fuel env ps g e = Accept (WhnfDone y).
Proof.
  intros [(n & bi & A & b & ->)|(i & xs & s)] c.
  - unfold whnf_round_step. now rewrite c.
  - unfold whnf_round_step. rewrite c. cbn [bind].
    assert (hook : core_reduce_native y = Accept None).
    { destruct y; try reflexivity. destruct y1; try reflexivity; discriminate. }
    assert (nat : core_reduce_nat rec fuel env g y = Accept None).
    { unfold core_reduce_nat. now rewrite s. }
    assert (stop : finish_whnf_unfold env ps y = Accept (WhnfDone y)).
    { unfold finish_whnf_unfold,core_unfold. now rewrite s. }
    destruct y; try discriminate.
    + exact stop.
    + rewrite hook. cbn [bind]. rewrite nat. exact stop.
Qed.

Theorem public_core env ps g fuel e : program g e -> core_supported env e = true ->
  whnf fuel env ps g e = core fuel env ps g e.
Proof.
  intros h s. destruct fuel as [|n]; [reflexivity|].
  unfold whnf. rewrite s.
  change (whnf_loop (whnf_round_limit NormalReduction)
    (checker n env ps) n env ps g e = core (S n) env ps g e).
  destruct (@core_sound env ps g (S n) e h) as [c|(y & c & r & q)]; rewrite c;
    rewrite expand_core in c.
  - assert (out : whnf_round_step (checker n env ps) n env ps g e = Decline OutOfFuel)
      by (unfold whnf_round_step; now rewrite c).
    unfold whnf_loop. destruct (whnf_round_limit NormalReduction) as [|k] eqn:l;
      [reflexivity|apply run_whnf_rounds_decline;exact out].
  - exact (ExecutableIota.first_round (quiet_finish q c)).
Qed.

(** Fuel counts batches. Any n-step path to a normal form succeeds at
    n+2 or more, even when the normal form is an applied variable. *)
Inductive count : nat -> expr -> expr -> Prop :=
| done e : count 0 e e
| more n e x y : raw e x -> count n x y -> count (S n) e y.

Lemma count_path e y : VRTClosure raw e y -> exists n, count n e y.
Proof.
  intro r. apply VRTC_to_hd in r. induction r as [x|x a b h _ ih].
  - exists 0. constructor.
  - destruct ih as [n r]. exists (S n). econstructor; eassumption.
Qed.

Lemma residual e x : VRTClosure raw e x ->
  forall n y, count n e y -> (forall z, ~ raw y z) ->
  exists m, m <= n /\ count m x y.
Proof.
  induction 1 as [|a b _ ih s]; intros n y steps normal.
  - exists n. now split.
  - destruct (ih n _ steps normal) as [m [le r]].
    inversion r; subst; [exfalso; eapply normal; eassumption|].
    match goal with h : raw a ?w |- _ =>
      let eq := fresh in pose proof (raw_det s h) as eq; subst w
    end.
    eexists. split; [|eassumption]. lia.
Qed.

Theorem core_complete env ps g fuel : forall n e y,
  program g e -> count n e y -> (forall z, ~ raw y z) ->
  n+2 <= fuel -> core fuel env ps g e = Accept y.
Proof.
  induction fuel as [|f ih]; intros n e y h path normal room; [lia|].
  destruct (classify_core h) as [[q out]|(z & z' & a & b & step)].
  - inversion path; subst.
    + destruct f as [|f]; [lia|exact (proj2 (out env ps f))].
    + exfalso. eapply quiet_normal; eassumption.
  - rewrite step. pose proof (progress_scope h (VRTC_head a b)) as after.
    inversion path; subst; [exfalso; eapply normal;eassumption|].
    match goal with p : raw e ?w |- _ =>
      let eq := fresh in pose proof (raw_det a p) as eq; subst w
    end.
    match goal with r : count ?m z y |- _ =>
      destruct (residual b r normal) as [k [le tail]]
    end.
    eapply ih; [exact after|exact tail|exact normal|lia].
Qed.

Theorem public_result env ps g e y :
  program g e -> core_supported env e = true ->
  ((exists fuel, whnf fuel env ps g e = Accept y) <->
   VRTClosure raw e y /\ (forall z, ~raw y z)).
Proof.
  intros h s. split.
  - intros [fuel ok]. rewrite (public_core ps fuel h s) in ok.
    destruct (@core_sound env ps g fuel e h) as [no|(x & yes & r & q)]; [congruence|].
    rewrite ok in yes. injection yes as <-. exact (conj r (quiet_normal q)).
  - intros [r q]. destruct (count_path r) as [n path]. exists (n+2).
    rewrite (public_core ps _ h s). exact (core_complete env ps h path q (le_n _)).
Qed.

Theorem result_image env ps g k p q t y :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ((exists fuel, whnf fuel env ps g (emit p t) = Accept y) <->
    exists u, VRTClosure labelled_wh t u /\ y = emit p u /\
      forall v, ~wh_step (forget u) v).
Proof.
  intros sg sc rd. assert (pg : program g (emit p t)) by (exists k,p,t;auto).
  rewrite (public_result ps y pg (read_supported (emit_read rd sc) env)), raw_image.
  split.
  - intros [[u [r ->]] norm]. exists u. rewrite <- (raw_normal p u). auto.
  - intros (u & r & -> & norm). split; [now exists u|].
    exact (proj2 (raw_normal p u) norm).
Qed.

Theorem halting env ps g k p q t :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ((exists fuel y, whnf fuel env ps g (emit p t) = Accept y) <-> wh_halts (forget t)).
Proof.
  intros sg sc rd. split.
  - intros [fuel [y ok]].
    destruct (proj1 (result_image env y sg sc rd) (ex_intro _ _ ok)) as (u & r & _ & norm).
    exists (forget u). rewrite forget_image. split; [now exists u|assumption].
  - intros [v [r norm]]. rewrite forget_image in r. destruct r as [u [r <-]].
    destruct (proj2 (result_image env (emit p u) sg sc rd)
      (ex_intro _ u (conj r (conj eq_refl norm)))) as [fuel ok].
    now exists fuel,(emit p u).
Qed.

Theorem runs_out env ps g k p q t :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  (~ wh_halts (forget t) <->
   forall fuel, whnf fuel env ps g (emit p t) = Decline OutOfFuel).
Proof.
  intros sg sc rd. rewrite <- (halting env sg sc rd).
  split.
  - intros diverge fuel. assert (pg : program g (emit p t)) by (exists k,p,t;auto).
    rewrite (public_core ps fuel pg (read_supported (emit_read rd sc) env)) in *.
    destruct (@core_sound env ps g fuel _ pg) as [no|(x & yes & r & q')]; [exact no|].
    exfalso. apply diverge. exists fuel,x. now rewrite (public_core ps fuel pg
      (read_supported (emit_read rd sc) env)).
  - intros h [n [y ok]]. now rewrite h in ok.
Qed.

(** Exact weak-head outputs via the signature-and-call reader. *)
Lemma label_scope_steps k t u : Arrows.scoped k t -> VRTClosure labelled_wh t u ->
  Arrows.scoped k u.
Proof. intros sc h. induction h; [assumption|eapply labelled_scope; eassumption]. Qed.

Theorem project_result env ps g k p q t E U pat G y :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ((exists fuel z, whnf fuel env ps g (emit p t) = Accept z /\
      read ps k z = Some y) <->
   VWHRedS E U pat G (labelled q t) y /\ VWHNF E U pat G y).
Proof.
  intros sg sc rd. rewrite labelled_wh_image. split.
  - intros [fuel [z [ok readback]]].
    destruct (proj1 (result_image env z sg sc rd) (ex_intro _ _ ok)) as (u & r & -> & norm).
    rewrite (emit_read rd (label_scope_steps sc r)) in readback. injection readback as <-.
    split; [now exists u|now apply labelled_whnf].
  - intros [[u [r <-]] norm].
    destruct (proj2 (result_image env (emit p u) sg sc rd)
      (ex_intro _ u (conj r (conj eq_refl (proj2 (labelled_whnf E U pat G q u) norm)))))
      as [fuel h].
    exists fuel,(emit p u). exact (conj h (emit_read rd (label_scope_steps sc r))).
Qed.

Lemma context_slots ps bs G : CallReader.context ps bs = Some G ->
  forall i, i < length G -> exists A, nth_error bs i = Some (Build_binding A None).
Proof.
  revert G. induction bs as [|[A [v|]] bs ih]; intros G h i lt; try discriminate.
  - injection h as <-. inversion lt.
  - cbn [CallReader.context] in h.
    destruct (read ps (length bs) A), (CallReader.context ps bs) eqn:b; try discriminate.
    injection h as <-. destruct i.
    + exists A. reflexivity.
    + exact (ih _ eq_refl _ (proj2 (Nat.succ_lt_mono _ _) lt)).
Qed.

Theorem typed_outputs E env ps g G n p q t T :
  VEnvWF E -> GenericProgram.identity_test E ->
  CallReader.context ps (bound_context g) = Some G ->
  VCtxWF E (length ps) G -> reads ps (length G) p q ->
  n <= length G -> proof_slots E (length ps) G n -> Arrows.scoped n t ->
  (forall i, VHasType E (length ps) G (q i) (VSort VLZero)) ->
  exists x A, read ps (length G) (emit p t) = Some x /\
    read ps (length G) (etch p T) = Some A /\
    VHasType E (length ps) G x A /\
    forall fuel z, whnf fuel env ps g (emit p t) = Accept z ->
    exists y, read ps (length G) z = Some y /\ VHasType E (length ps) G y A /\
      forall pat, VWHRedS E (length ps) pat G x y /\ VWHNF E (length ps) pat G y.
Proof.
  intros wf test ctx wg rd le proof sc hp.
  pose proof (proj2 (labelled_iff_identity wf) test) as all.
  assert (sg : slots g (length G)) by exact (context_slots ctx).
  assert (wide : Arrows.scoped (length G) t).
  { clear -le sc. revert n le sc. generalize (length G).
    induction t; cbn; intros; [lia|eapply IHt; [|eassumption]; lia|firstorder]. }
  exists (labelled q t),(Universal.read_tree q T).
  split; [exact (emit_read rd wide)|]. split; [exact (etch_read T rd)|].
  split; [exact (all _ _ _ _ _ _ wg proof sc hp)|].
  intros fuel z ok.
  destruct (proj1 (result_image env z sg wide rd) (ex_intro _ _ ok)) as (u & r & -> & norm).
  exists (labelled q u). split; [exact (emit_read rd (label_scope_steps wide r))|].
  split; [exact (all _ _ _ _ _ _ wg proof (label_scope_steps sc r) hp)|].
  intro pat. split; [rewrite labelled_wh_image;now exists u|now apply labelled_whnf].
Qed.

(** Cost bound in ordinary, unlabelled weak-head contractions. *)
Inductive ticks : nat -> tm unit -> tm unit -> Prop :=
| ticks_done t : ticks 0 t t
| ticks_more n t u v : wh_step t u -> ticks n u v -> ticks (S n) t v.

Lemma ticks_count p n t y : ticks n t y ->
  forall u, t = forget u -> exists v, y = forget v /\ count n (emit p u) (emit p v).
Proof.
  induction 1; intros u0 e.
  - exists u0. split; [assumption|constructor].
  - destruct (forget_reflect H e) as [j [s r]].
    destruct (IHticks j (eq_sym r)) as [v' [f c]]. exists v'. split; [exact f|].
    exact (more (raw_emit p s) c).
Qed.

Theorem budget env ps g k p q t n y :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ticks n (forget t) y -> (forall z, ~ wh_step y z) ->
  exists u, y = forget u /\ forall fuel, n+2 <= fuel ->
    whnf fuel env ps g (emit p t) = Accept (emit p u).
Proof.
  intros sg sc rd path norm.
  destruct (@ticks_count p n _ _ path t eq_refl) as [u [-> h]].
  exists u. split; [reflexivity|]. intros fuel le.
  assert (pg : program g (emit p t)) by (exists k,p,t;auto).
  rewrite (public_core ps fuel pg (read_supported (emit_read rd sc) env)).
  exact (core_complete env ps pg h (proj2 (raw_normal p u) norm) le).
Qed.

(** An applied variable needs one extra depth check. Consecutive
    identities reveal the next head only after substitution. *)
Definition neutral : tm tree := app (var 0) (var 0).
Fixpoint chain n :=
  match n with
  | 0 => neutral
  | S i => app (lam (leaf 0) (var 0)) (chain i)
  end.

Lemma chain_ticks n : ticks n (forget (chain n)) (forget neutral).
Proof.
  induction n; [constructor|].
  exact (ticks_more (wh_beta (var 0) (forget (chain n))) IHn).
Qed.

Lemma chain_scope n : Arrows.scoped 1 (chain n).
Proof. induction n; cbn [chain neutral Arrows.scoped]; intuition lia. Qed.

Lemma chain_core env ps g p n : slots g 1 -> forall fuel,
  core fuel env ps g (emit p (chain n)) =
  if n+2 <=? fuel then Accept (emit p neutral) else Decline OutOfFuel.
Proof.
  intro sg. induction n; intros [|f]; try reflexivity.
  - destruct (sg 0 (le_n 1)) as [A h]. pose proof (core_neutral env ps (EBVar 0) [] f h) as out. destruct f; exact out.
  - exact (eq_trans (apply_batch env ps g NameAnon BDefault (p 0) (EBVar 0)
      (emit p (chain n)) [] f) (IHn f)).
Qed.

Theorem sharp env ps g p q n : slots g 1 -> reads ps 1 p q -> forall fuel,
  whnf fuel env ps g (emit p (chain n)) =
  if n+2 <=? fuel then Accept (emit p neutral) else Decline OutOfFuel.
Proof.
  intros sg rd fuel.
  assert (pg : program g (emit p (chain n))) by (exists 1,p,(chain n);auto using chain_scope).
  rewrite (public_core ps fuel pg (read_supported (emit_read rd (chain_scope n)) env)).
  exact (chain_core env ps p n sg fuel).
Qed.

Lemma neutral_normal : forall z, ~wh_step (forget neutral) z.
Proof.
  intros z h. change (wh_step (app (var 0) (var 0)) z) in h.
  inversion h; subst. match goal with h : wh_step (var _) _ |- _ => inversion h end.
Qed.

(** The slot condition is essential, even with a supported and readable
    expression. A local definition can make a source variable loop. *)
Definition cycle := emit (fun _ => ESort LZero)
  (label (fun _ => leaf 0) Reduction.omega).
Definition bad_slot := push_binding empty_context (ESort LZero) (Some cycle).

Lemma cycle_unlift : Syntax.lift 1 0 cycle = cycle.
Proof. reflexivity. Qed.

Theorem slot_control env ps :
  (forall k, whnf k env ps bad_slot (EBVar 0) = Decline OutOfFuel) /\
  (forall k, whnf (S k) env ps (push_binding empty_context (ESort LZero) None)
    (EBVar 0) = Accept (EBVar 0)).
Proof.
  split; [|intro;reflexivity].
  assert (loop : forall k, core k env ps bad_slot cycle = Decline OutOfFuel).
  { intro k. induction k as [|k ih]; [reflexivity|].
    destruct k; [reflexivity|exact ih]. }
  intros [|k]; [reflexivity|].
  assert (step : whnf_round_step (checker k env ps) k env ps bad_slot (EBVar 0) =
      Decline OutOfFuel).
  { unfold whnf_round_step.
    change (whnf_core_step (checker k env ps) k env ps false bad_slot (EBVar 0))
      with (core k env ps bad_slot cycle). now rewrite loop. }
  change (whnf_loop (whnf_round_limit NormalReduction)
    (checker k env ps) k env ps bad_slot (EBVar 0) = Decline OutOfFuel).
  unfold whnf_loop. destruct (whnf_round_limit NormalReduction) as [|k']; [reflexivity|].
  now apply run_whnf_rounds_decline.
Qed.

(** A Scott classifier is itself an untyped lambda term. Branches
    are observed only through successful public whnf calls. *)
Section Classifier.
Context (env:environment) (ps:list name) (p:nat -> expr)
  (A:tree) (q:nat -> VExpr) (rd:reads ps 0 p q).

Definition succeeds t :=
  exists n z, whnf n env ps empty_context (emit p (label (fun _ : unit => A) t)) = Accept z.

Lemma succeeds_iff t : Arrows.scoped 0 t -> (succeeds t <-> wh_halts t).
Proof.
  intro h. pose proof (proj2 (scoped_label (fun _ : unit => A) t 0) h) as sc.
  unfold succeeds. rewrite (@halting env ps empty_context 0 p q _ ltac:(intros i lt; lia) sc rd).
  unfold forget. now rewrite roundtrip.
Qed.

Definition answers_machine d := forall t, Arrows.scoped 0 t ->
  forall a b, Arrows.scoped 0 a -> Arrows.scoped 0 b ->
    (succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test d (Scott.code t) a b) <-> succeeds a)) /\
    (~succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test d (Scott.code t) a b) <-> succeeds b)).

Theorem no_classifier d : Arrows.scoped 0 d -> ~ answers_machine d.
Proof.
  intros hd h. apply (Scott.no_decider hd).
  intros t ht a b ha hb. specialize (h t ht a b ha hb).
  assert (code := Scott.code_closed t).
  assert (s : Arrows.scoped 0 (Scott.test d (Scott.code t) a b))
    by exact (conj (conj (conj hd code) ha) hb).
  rewrite (succeeds_iff (t:=app t (Scott.code t)) (conj ht code)),
    (succeeds_iff s), (succeeds_iff ha), (succeeds_iff hb) in h. exact h.
Qed.
End Classifier.

(** One batch can contain arbitrarily many ordinary contractions.
    The extra factors of depth in sharp arise only when the checker
    must inspect the result of an earlier batch. *)
Module Batched.
Local Abbreviation I := Reduction.identity.
Fixpoint prefix n := match n with
  | 0 => I
  | S k => lam tt (prefix k)
  end.
Fixpoint feed n t := match n with
  | 0 => t
  | S k => feed k (app t I)
  end.
Definition source n := feed n (prefix n).
Definition leaves (_:nat) := ESort LZero.
Definition code t := emit leaves (label (fun _ : unit => leaf 0) t).

Lemma feed_step n t u : wh_step t u -> wh_step (feed n t) (feed n u).
Proof.
  revert t u. induction n; intros t u h; [exact h|apply IHn;now apply wh_app].
Qed.

Lemma prefix_sub n : forall d x, sub d x (prefix n) = prefix n.
Proof.
  induction n; intros d x; [reflexivity|].
  cbn [prefix sub]. now rewrite IHn.
Qed.

Theorem cost n : ticks n (source n) I.
Proof.
  induction n; [constructor|]. unfold source in *.
  pose proof (feed_step n (wh_beta (prefix n) I)) as step.
  rewrite prefix_sub in step. exact (ticks_more step IHn).
Qed.

Lemma all_scoped n : Arrows.scoped 0 (source n).
Proof.
  assert (p : forall k, Arrows.scoped k (prefix n)).
  { induction n; intro k; [cbn;lia|apply IHn]. }
  assert (h : forall t, Arrows.scoped 0 t -> Arrows.scoped 0 (feed n t)).
  { clear p. induction n; intros t ht; [exact ht|apply IHn;split;[exact ht|apply le_n]]. }
  exact (h _ (p 0)).
Qed.

Lemma spine n t : code (feed n t) = core_apps (code t) (repeat (code I) n).
Proof. revert t. induction n; intro t; [reflexivity|exact (IHn (app t I))]. Qed.

Lemma collected n values :
  core_beta_collect (code (prefix n)) (repeat (code I) n) values = code I.
Proof.
  revert values. induction n; intros [|v vs]; try reflexivity; apply IHn.
Qed.

Theorem compressed env ps g n fuel :
  whnf fuel env ps g (code (source (S n))) =
  if 2 <=? fuel then Accept (code I) else Decline OutOfFuel.
Proof.
  set (t := label (fun _ : unit => leaf 0) (source (S n))).
  assert (sc : Arrows.scoped 0 t) by (apply scoped_label, all_scoped).
  assert (pg : program g (code (source (S n)))).
  { exists 0,leaves,t. split; [intros i h;lia|exact (conj sc eq_refl)]. }
  assert (rd : reads ps 0 leaves (fun _ => VSort VLZero)) by (intro;reflexivity).
  rewrite (public_core ps fuel pg (read_supported (emit_read rd sc) env)).
  unfold source. rewrite spine. destruct fuel as [|f]; [reflexivity|].
  refine (eq_trans (@apply_batch env ps g NameAnon BDefault (ESort LZero)
    (code (prefix n)) (code I) (repeat (code I) n) f) _).
  change (core f env ps g (core_beta_collect (code (prefix n)) (repeat (code I) n) [code I]) =
    if 2 <=? S f then Accept (code I) else Decline OutOfFuel).
  rewrite collected. destruct f;reflexivity.
Qed.
End Batched.

Print Assumptions labelled_scope.
Print Assumptions progress_scope.
Print Assumptions shape.
Print Assumptions raw_head.
Print Assumptions quiet_normal.
Print Assumptions raw_det.
Print Assumptions expand_core.
Print Assumptions apply_batch.
Print Assumptions core_var.
Print Assumptions core_neutral.
Print Assumptions classify_core.
Print Assumptions core_sound.
Print Assumptions quiet_finish.
Print Assumptions public_core.
Print Assumptions count_path.
Print Assumptions residual.
Print Assumptions core_complete.
Print Assumptions public_result.
Print Assumptions result_image.
Print Assumptions halting.
Print Assumptions runs_out.
Print Assumptions label_scope_steps.
Print Assumptions project_result.
Print Assumptions context_slots.
Print Assumptions typed_outputs.
Print Assumptions ticks_count.
Print Assumptions budget.
Print Assumptions chain_ticks.
Print Assumptions chain_scope.
Print Assumptions chain_core.
Print Assumptions sharp.
Print Assumptions neutral_normal.
Print Assumptions cycle_unlift.
Print Assumptions slot_control.
Print Assumptions succeeds_iff.
Print Assumptions no_classifier.
Print Assumptions Batched.feed_step.
Print Assumptions Batched.prefix_sub.
Print Assumptions Batched.cost.
Print Assumptions Batched.all_scoped.
Print Assumptions Batched.spine.
Print Assumptions Batched.collected.
Print Assumptions Batched.compressed.
