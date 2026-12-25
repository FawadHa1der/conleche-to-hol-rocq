(** First-hit stability for the virtual analysis table. The original
    site was checked before extension. Arbitrary local replacements
    need no type certificate. Admission applies only to actual inputs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import ArrowMachine BottomView.
From Joint Require BottomRawInfer.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadPump HeadExact.
From Bridge Require Chronology Admitted RankPaths Release.
From Live Require Suspend Probe.
From Peel Require Strip Lookup Refine Charge Preserve Residual Expose Stable.
From Zeta Require Sweep Endpoint.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition keeps env out := forall n d,find_decl n env=Some d -> find_decl n out=Some d.
Definition known env w := forall n,In n w -> Chronology.present env n.

Lemma old env out n : keeps env out -> Chronology.present env n ->
    find_decl n env=find_decl n out.
Proof.
  intros follows found. unfold Chronology.present in found.
  destruct (find_decl n env) as [d|] eqn:yes;[symmetry;now apply follows|contradiction].
Qed.

Lemma lift limit env out : keeps env out ->
  keeps (Sweep.table limit env) (Sweep.table limit out).
Proof.
  intros follows n d. rewrite !Sweep.lookup.
  destruct (find_decl n env) as [v|] eqn:get;[now rewrite (follows n v get)|discriminate].
Qed.

Lemma strip env out : keeps env out -> keeps (Strip.erase env) (Strip.erase out).
Proof.
  intros follows n d. rewrite !Lookup.lookup.
  destruct (find_decl n env) as [v|] eqn:get;[now rewrite (follows n v get)|discriminate].
Qed.

Lemma names limit env w : known env w -> known (Sweep.table limit env) w.
Proof.
  intros all n member. specialize (all n member).
  unfold Chronology.present in *. rewrite Sweep.lookup. now destruct (find_decl n env).
Qed.

Lemma prior h env more out : check_declarations h env more=Accept out -> keeps env out.
Proof.
  intros ok n d yes. exact (proj1 (@Chronology.earlier h env more out ok n d yes)).
Qed.

Section Tables.
Variables (env out:environment) (w:list name).
Hypothesis ord:Chronology.ordered env.
Hypothesis all:known env w.
Hypothesis unchanged:keeps env out.

Lemma route :
  exists ds r,decide (Strip.erase env) w=Some (ds,r) /\
    decide (Strip.erase out) w=Some (ds,r) /\
    Charge.high env ds=Charge.high out ds /\
    Charge.prior env ds=Charge.prior out ds /\
    Charge.final_depth env ds=Charge.final_depth out ds /\
    forall n,In n r -> Strip.depth env n=Strip.depth out n /\
       Residual.view env n=Residual.view out n.
Proof.
  pose proof (Lookup.chronological ord) as order.
  assert (seen:known (Strip.erase env) w).
  { intros n hit. apply Preserve.present. now apply all. }
  destruct (@Admitted.known (Strip.erase env) w order seen)
    as (ds & r & hit & _ & found & _).
  assert (same:forall n,In n (ds++r) -> find_decl n env=find_decl n out).
  { intros n member. exact (@old env out n unchanged (proj1 (@Preserve.present env n) (found n member))). }
  assert (fee:forall n,In n ds -> Strip.depth env n=Strip.depth out n).
  { intros n mem. unfold Strip.depth. rewrite same;[reflexivity|apply in_or_app;now left]. }
  destruct (@Preserve.costs env out ds fee) as [a [b c]].
  exists ds,r. split;[exact hit|]. split.
  - exact (@RankPaths.preserve _ _ _ _ (Admitted.closure order) hit seen _ (strip unchanged)).
  - split;[assumption|]. split;[assumption|]. split;[assumption|].
    intros n mem. unfold Strip.depth,Residual.view,read,Suspend.peek.
    rewrite !Lookup.lookup,(same n ltac:(apply in_or_app;now right)). now split.
Qed.

Lemma conclusive m : Stable.conclusive env w m <-> Stable.conclusive out w m.
Proof.
  destruct route as (ds & r & one & two & _ & _ & _ & same).
  unfold Stable.conclusive. rewrite one,two. destruct r as [|n t];[reflexivity|].
  now rewrite (proj2 (same n (or_introl eq_refl))).
Qed.

Lemma observation : Refine.classify env w=Refine.classify out w.
Proof.
  destruct route as (ds & r & one & two & _ & _ & _ & same).
  unfold Refine.classify,Probe.classify. rewrite one,two.
  destruct r as [|n t];[reflexivity|]. destruct (_<?normal_whnf_rounds);[|reflexivity].
  now rewrite !Residual.inspect,(proj2 (same n (or_introl eq_refl))).
Qed.

Lemma outcomes mode m d us vs ctx y : Stable.conclusive env w m -> program ctx y ->
    run_whnf_rounds m (step mode env us ctx d) (wrap w y)=
    run_whnf_rounds m (step mode out vs ctx d) (wrap w y).
Proof.
  intros ready pg. destruct route as (ds & r & one & two & high & pre & last & same).
  unfold Stable.conclusive in ready. rewrite one in ready.
  apply HeadDecision.finite_iff in one as [first _].
  apply HeadDecision.finite_iff in two as [second _].
  destruct r as [|n t].
  - rewrite (@Expose.rounds mode env us ctx y w ds m d pg first),
      (@Expose.rounds mode out vs ctx y w ds m d pg second). now apply Stable.exposed.
  - pose proof (Release.local_safe pg) as guard.
    destruct (lt_dec (length ds) m) as [low|over].
    + destruct (same n (or_introl eq_refl)) as [fee eq].
      specialize (ready low). destruct (Residual.view env n) as [a|] eqn:view;[|contradiction].
      rewrite (@Residual.rounds mode env us ctx w ds n t a m d y first view guard),
        (@Residual.rounds mode out vs ctx w ds n t a m d y second (eq_sym eq) guard).
      unfold Residual.answer. now rewrite fee,high.
    + apply Nat.nlt_ge in over.
      rewrite (@Residual.spent mode env us ctx m w _ (HeadPump.cut first over) d y guard).
      exact (eq_sym (@Residual.spent mode out vs ctx m w _ (HeadPump.cut second over) d y guard)).
Qed.
End Tables.

Theorem run limit f rs env w k ps g x ty h more out :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  check_declarations h env more=Accept out ->
  Refine.run (Sweep.table limit env) w=Refine.run (Sweep.table limit out) w.
Proof.
  intros batch query ok.
  pose proof (@Chronology.chronological f rs env batch) as ord.
  pose proof (@Chronology.extend h env more out ok ord) as ext.
  pose proof (@Chronology.references _ w x (@Chronology.checked k env ps g _ ty tt query)) as visible.
  rewrite (@Refine.fast _ w (@Sweep.chronological limit env ord)),
    (@Refine.fast _ w (@Sweep.chronological limit out ext)).
  exact (@observation _ _ w (@Sweep.chronological limit env ord)
    (@names limit env w visible) (@lift limit env out (@prior h env more out ok))).
Qed.

Theorem rounds limit env out w mode m d us vs ctx y :
  Chronology.ordered env -> Chronology.ordered out -> known env w -> keeps env out ->
  Stable.conclusive (Sweep.table limit env) w m -> program ctx y ->
  run_whnf_rounds m (step mode env us ctx d) (wrap w y)=
  run_whnf_rounds m (step mode out vs ctx d) (wrap w y).
Proof.
  intros ord ext visible fixed ready pg.
  pose proof (@Sweep.chronological limit env ord) as plan.
  pose proof (@names limit env w visible) as valid.
  pose proof (@lift limit env out fixed) as kept.
  pose proof (proj1 (@conclusive _ _ w plan valid kept m) ready) as ready'.
  rewrite (@Endpoint.rounds limit mode env us ctx w y m d ord ready pg),
          (@Endpoint.rounds limit mode out vs ctx w y m d ext ready' pg).
  exact (@outcomes _ _ w plan valid kept mode m d us vs ctx y ready pg).
Qed.

Theorem methods limit f rs env w k ps g x ty mode :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  Stable.conclusive (Sweep.table limit env) w (whnf_round_limit mode) ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx y,program ctx y ->
    whnf_method (checker_mode mode fuel env us) ctx (wrap w y)=
    whnf_method (checker_mode mode fuel out vs) ctx (wrap w y).
Proof.
  intros batch query ready h more out ok [|d] us vs ctx y pg;[reflexivity|].
  pose proof (@Chronology.chronological f rs env batch) as ord.
  pose proof (@Chronology.extend h env more out ok ord) as ext.
  pose proof (@Chronology.references _ w x (@Chronology.checked k env ps g _ ty tt query)) as visible.
  exact (@rounds limit env out w mode _ d us vs ctx y ord ext visible
    (@prior h env more out ok) ready pg).
Qed.

Theorem checked limit f rs env w k ps g x ty :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  Refine.run (Sweep.table limit env) w<>None ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx t,program ctx (body t) ->
    whnf fuel env us ctx (wrap w (body t))=whnf fuel out vs ctx (wrap w (body t)).
Proof.
  intros batch query ready h more out ok [|d] us vs ctx t pg;[reflexivity|].
  apply (proj1 (@Stable.normal _ w (@Sweep.admitted limit f rs env batch))) in ready.
  unfold whnf,checker. rewrite !HeadExact.supported,!BottomRawInfer.support.
  exact (@methods limit f rs env w k ps g x ty NormalReduction batch query ready
    h more out ok (S d) us vs ctx _ pg).
Qed.

Print Assumptions old.
Print Assumptions lift.
Print Assumptions strip.
Print Assumptions names.
Print Assumptions prior.
Print Assumptions route.
Print Assumptions conclusive.
Print Assumptions observation.
Print Assumptions outcomes.
Print Assumptions run.
Print Assumptions rounds.
Print Assumptions methods.
Print Assumptions checked.
