(** Predictions computed on the stripped environment describe the
    unmodified checker. The original depth required for an output
    can be strictly larger than its stripped counterpart. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomView PrefixMatchAlias SeedTower ComposeData.
From Joint Require PolicyImage PolicyTrace BottomRawInfer Reduction Scott.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadPump.
From Bridge Require Observe Release Chronology.
From Live Require Probe.
From Peel Require Import Strip Charge.
From Peel Require Refine Expose Residual.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma last env ds n t x y a m : length ds<m ->
  ((exists f,Residual.answer env ds n (wrap t x) a m f=Accept y) <->
   Probe.result_at (Residual.report a n t (S (length ds)<?m)) x y).
Proof.
  intro room. unfold Residual.answer,Residual.result_of.
  destruct a as [| |v];cbn [Residual.report Probe.result_at Observe.result_at].
  - split;[|contradiction]. intros [f h]. destruct (high env ds<=?f),((0<?m-length ds) && (1<=?f));discriminate.
  - split.
    + intros [f h]. destruct (high env ds<=?f),((0<?m-length ds) && (1<=?f));try discriminate. now injection h as <-.
    + intro eq. exists (S (high env ds)). rewrite (proj2 (Nat.leb_le _ _) (Nat.le_succ_diag_r _)),
        (proj2 (Nat.ltb_lt 0 (m-length ds)) ltac:(lia)). now subst y.
  - assert (more:(1<?m-length ds)=(S (length ds)<?m)).
    { apply Bool.eq_true_iff_eq. rewrite !Nat.ltb_lt. lia. }
    rewrite more. split.
    + intros [f e]. destruct (high env ds<=?f),(S (length ds)<?m), (1<=?f), (S (depth env n)<=?f);
        try discriminate;injection e as <-;auto.
    + intros [fits ->]. exists (S (high env ds+depth env n)).
      rewrite fits,(proj2 (Nat.leb_le (high env ds) (S (high env ds+depth env n))) ltac:(lia)),
        (proj2 (Nat.leb_le (S (depth env n)) (S (high env ds+depth env n))) ltac:(lia)). reflexivity.
Qed.

Lemma blocked env ps g w ds x y :
  scan (erase env) normal_whnf_rounds w=Some (ds,Spent) ->
  safe x -> core_supported env x=true ->
  ~exists f,whnf f env ps g (wrap w x)=Accept y.
Proof.
  intros hit guard ok [f h]. rewrite (@Residual.timeout env ps g w ds f x hit guard ok) in h.
  discriminate.
Qed.

Theorem outputs env w o ps g x y :
  Refine.classify env w=Some o -> program g x -> core_supported env x=true ->
  ((exists f,whnf f env ps g (wrap w x)=Accept y) <-> Probe.result_at o x y).
Proof.
  intros c pg ok. pose proof (Release.local_safe pg) as guard.
  unfold Refine.classify,Probe.classify in c.
  destruct (decide (erase env) w) as [[ds r]|] eqn:hit.
  - apply HeadDecision.finite_iff in hit as [route fin].
    destruct (Nat.ltb_spec (length ds) normal_whnf_rounds) as [room|over].
    + destruct r as [|n t].
      * injection c as <-. rewrite (@Expose.image env ps g x w ds y pg route ok).
        cbn [Probe.result_at Observe.result_at]. tauto.
      * rewrite Residual.inspect in c. destruct (Residual.view env n) as [a|] eqn:get;
          [|discriminate]. injection c as <-.
        rewrite <-(@last env ds n t x y a normal_whnf_rounds room). split.
        -- intros [[|f] h];[discriminate|]. exists f.
           now rewrite (@Residual.public env ps g w ds n t a f x route get guard ok) in h.
        -- intros [f h]. exists (S f).
           now rewrite (@Residual.public env ps g w ds n t a f x route get guard ok).
    + injection c as <-. split;[|contradiction].
      exact (@blocked env ps g w _ x y (HeadPump.cut route over) guard ok).
  - injection c as <-. pose proof (proj1 (HeadDecision.infinite_iff _ _) hit) as inf.
    destruct (inf normal_whnf_rounds) as [ds spent]. split;[|contradiction].
    exact (@blocked env ps g w ds x y spent guard ok).
Qed.

Theorem halts env w o ps g p t :
  Refine.classify env w=Some o -> program g (emit p t) -> core_supported env (emit p t)=true ->
  ((exists f y,whnf f env ps g (wrap w (emit p t))=Accept y) <->
    Probe.predicts o (wh_halts (forget t))).
Proof.
  intros c pg ok.
  transitivity (exists y,Probe.result_at o (emit p t) y).
  - split.
    + intros (f&y&e). exists y. apply (@outputs env w o ps g _ y c pg ok). now exists f.
    + intros [y result]. destruct (proj2 (@outputs env w o ps g _ y c pg ok) result) as [f yes].
      now exists f,y.
  - destruct o as [[|n u|]|beta z u];cbn [Probe.predicts Probe.result_at Observe.predicts Observe.result_at].
    + apply PolicyTrace.reaches.
    + split;[auto|intro;eexists;reflexivity].
    + firstorder.
    + split;[intros [y [h _]];exact h|intro h;eexists;split;[exact h|reflexivity]].
Qed.

Theorem observes env w o colour :
  (forall t,forget (colour t)=t) -> Refine.classify env w=Some o ->
  forall t,Arrows.scoped 0 t ->
    (Observe.succeeds env w colour t <-> Probe.predicts o (wh_halts t)).
Proof.
  intros eq c t sc. assert (pg:program empty_context (body (colour t))).
  { exists 0,BottomWorld.bottom,(colour t). split;[intros i lt;lia|]. split;[|reflexivity].
    apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
    change (Arrows.scoped 0 (forget (colour t))). now rewrite eq. }
  unfold Observe.succeeds,body.
  rewrite (@halts env w o [] empty_context BottomWorld.bottom (colour t) c pg
    (BottomRawInfer.support env (colour t))). now rewrite eq.
Qed.

Print Assumptions last.
Print Assumptions blocked.
Print Assumptions outputs.
Print Assumptions halts.
Print Assumptions observes.
