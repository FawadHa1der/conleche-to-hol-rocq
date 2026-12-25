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
From Zeta Require Import Extension.
From Relay Require Rewrite Site.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma lift limit env out : keeps env out ->
  keeps (Rewrite.table limit env) (Rewrite.table limit out).
Proof.
  intros follows n d. rewrite !Rewrite.lookup.
  destruct (find_decl n env) as [v|] eqn:get;[now rewrite (follows n v get)|discriminate].
Qed.

Lemma names limit env w : known env w -> known (Rewrite.table limit env) w.
Proof.
  intros all n member. specialize (all n member).
  unfold Chronology.present in *. rewrite Rewrite.lookup. now destruct (find_decl n env).
Qed.

Theorem run limit f rs env w k ps g x ty h more out :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  check_declarations h env more=Accept out ->
  Refine.run (Rewrite.table limit env) w=Refine.run (Rewrite.table limit out) w.
Proof.
  intros batch query ok.
  pose proof (@Chronology.chronological f rs env batch) as ord.
  pose proof (@Chronology.extend h env more out ok ord) as ext.
  pose proof (@Chronology.references _ w x (@Chronology.checked k env ps g _ ty tt query)) as visible.
  rewrite (@Refine.fast _ w (@Rewrite.chronological limit env ord)),
    (@Refine.fast _ w (@Rewrite.chronological limit out ext)).
  exact (@observation _ _ w (@Rewrite.chronological limit env ord)
    (@names limit env w visible) (@lift limit env out (@prior h env more out ok))).
Qed.

Theorem rounds limit env out w mode m d us vs ctx y :
  Chronology.ordered env -> Chronology.ordered out -> known env w -> keeps env out ->
  Stable.conclusive (Rewrite.table limit env) w m -> program ctx y ->
  run_whnf_rounds m (step mode env us ctx d) (wrap w y)=
  run_whnf_rounds m (step mode out vs ctx d) (wrap w y).
Proof.
  intros ord ext visible fixed ready pg.
  pose proof (@Rewrite.chronological limit env ord) as plan.
  pose proof (@names limit env w visible) as valid.
  pose proof (@lift limit env out fixed) as kept.
  pose proof (proj1 (@conclusive _ _ w plan valid kept m) ready) as ready'.
  rewrite (@Site.rounds limit mode env us ctx w y m d ord ready pg),
          (@Site.rounds limit mode out vs ctx w y m d ext ready' pg).
  exact (@outcomes _ _ w plan valid kept mode m d us vs ctx y ready pg).
Qed.

Theorem methods limit f rs env w k ps g x ty mode :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  Stable.conclusive (Rewrite.table limit env) w (whnf_round_limit mode) ->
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
  Refine.run (Rewrite.table limit env) w<>None ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx t,program ctx (body t) ->
    whnf fuel env us ctx (wrap w (body t))=whnf fuel out vs ctx (wrap w (body t)).
Proof.
  intros batch query ready h more out ok [|d] us vs ctx t pg;[reflexivity|].
  apply (proj1 (@Stable.normal _ w (@Rewrite.admitted limit f rs env batch))) in ready.
  unfold whnf,checker. rewrite !HeadExact.supported,!BottomRawInfer.support.
  exact (@methods limit f rs env w k ps g x ty NormalReduction batch query ready
    h more out ok (S d) us vs ctx _ pg).
Qed.

Print Assumptions lift.
Print Assumptions names.
Print Assumptions run.
Print Assumptions rounds.
Print Assumptions methods.
Print Assumptions checked.
