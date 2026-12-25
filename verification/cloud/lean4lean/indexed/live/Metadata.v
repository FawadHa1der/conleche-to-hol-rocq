(** A definition outside the forwarding grammar can still release
    an arbitrary local program. Each metadata node consumes one unit
    of depth fuel inside the beta round, without using a new round. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import WeakHead LabelledProgram ArrowReader ArrowMachine.
From Joint Require PolicyCore PolicyImage PolicyTrace.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadExact HeadDecision.
From Bridge Require Bare Release.
From Live Require Import Resume.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint layers h x :=
  match h with 0=>x | S d=>EMData (layers d x) end.

Definition endpoint env n h :=
  exists i ty hint j b a,find_decl n env=
    Some (row i ty hint (Some (ELam j b a (layers (S h) (EBVar 0))))).

Lemma outside env n h : endpoint env n h -> read env n=None.
Proof. intros (i & ty & hint & j & b & a & get). unfold read. now rewrite get. Qed.

Lemma subst h x : instantiate_many (layers h (EBVar 0)) [x]=layers h x.
Proof. induction h;[reflexivity|exact (f_equal EMData IHh)]. Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (x:expr).
Hypothesis pg:program g x.
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma depth h f : PolicyCore.local mode f env ps g (layers h x)=
  PolicyCore.local mode (f-h) env ps g x.
Proof.
  revert f. induction h as [|h ih];intro f;[now rewrite Nat.sub_0_r|].
  destruct f as [|f];[reflexivity|exact (ih f)].
Qed.

Lemma beta m f j b a h :
  run (S m) f (EApp (ELam j b a (layers (S h) (EBVar 0))) x)=core (f-S h) env ps g x.
Proof.
  assert (eq:whnf_core_step (checker_mode mode f env ps) f env ps false g
     (EApp (ELam j b a (layers (S h) (EBVar 0))) x)=core (f-S h) env ps g x).
  { change (PolicyCore.local mode (S f) env ps g
       (core_apps (ELam j b a (layers (S h) (EBVar 0))) [x])=core (f-S h) env ps g x).
    rewrite PolicyCore.apply_batch.
    change (PolicyCore.local mode f env ps g (instantiate_many (layers (S h) (EBVar 0)) [x])=core (f-S h) env ps g x).
    rewrite subst,depth. now apply PolicyCore.stable. }
  destruct (@core_sound env ps g (f-S h) x pg) as [miss|(y & yes & _ & quiet)].
  - rewrite miss in eq |- *. apply run_whnf_rounds_decline.
    unfold step,whnf_round_step. now rewrite eq.
  - rewrite yes in eq |- *. pose proof (quiet_finish quiet eq) as ok.
    unfold step. cbn [run_whnf_rounds]. now rewrite ok.
Qed.

Lemma last n h p m f : endpoint env n h ->
  run m f (start p (call n x))=
  if 1<?m then core (f-S h) env ps g x else Decline OutOfFuel.
Proof.
  intros (i & ty & hint & j & b & a & get).
  destruct m as [|m];[reflexivity|]. cbn [run_whnf_rounds].
  rewrite (@HeadStep.first mode env ps g n i ty hint _ get f p x (Release.local_safe pg)).
  destruct m as [|m];[destruct (enter p f);reflexivity|].
  destruct p,f as [|[|f]];try reflexivity;apply beta.
Qed.

Theorem rounds w ds n h m f :
  decide env w=Some (ds,[n]) -> endpoint env n h ->
  run m f (wrap w x)=
  if S (length ds)<?m then core (f-S h) env ps g x else Decline OutOfFuel.
Proof.
  intros hit get. apply HeadDecision.finite_iff in hit as [path fin].
  rewrite (@resume mode env ps g w ds [n] path fin false m f x
    : run m f (wrap w x)=_).
  rewrite (@Bare.no_hooks env x w ds _ (Release.local_safe pg)). unfold jump.
  change (wrap [n] x) with (call n x). rewrite (@last n h _ _ _ get).
  assert (same:(1<?m-length ds)=(S (length ds)<?m)).
  { apply Bool.eq_true_iff_eq. rewrite !Nat.ltb_lt. lia. }
  rewrite same. destruct (paid _ _ _) eqn:en;[reflexivity|].
  destruct (S (length ds)<?m);[|reflexivity].
  destruct (length ds) as [|[|d]],f as [|[|f]];try discriminate;reflexivity.
Qed.

Theorem method w ds n h fuel :
  decide env w=Some (ds,[n]) -> endpoint env n h ->
  whnf_method (checker_mode mode fuel env ps) g (wrap w x)=
  if S (length ds)<?whnf_round_limit mode
  then core (fuel-S (S h)) env ps g x else Decline OutOfFuel.
Proof.
  intros hit get. destruct fuel as [|f];[destruct (_<?_);reflexivity|].
  exact (@rounds w ds n h _ f hit get).
Qed.
End Run.

Section Public.
Variables (env:environment) (w ds:list name) (n:name) (h:nat)
  (ps:list name) (g:context) (x:expr).
Hypotheses (route:decide env w=Some (ds,[n])) (get:endpoint env n h)
  (pg:program g x) (ok:core_supported env x=true).

Theorem public fuel :
  whnf fuel env ps g (wrap w x)=
  if S (length ds)<?normal_whnf_rounds
  then core (fuel-S (S h)) env ps g x else Decline OutOfFuel.
Proof.
  destruct fuel as [|f];[destruct (_<?_);reflexivity|].
  unfold whnf. rewrite HeadExact.supported,ok.
  exact (@method NormalReduction env ps g x pg w ds n h (S f) route get).
Qed.

Theorem image y :
  (exists f,whnf f env ps g (wrap w x)=Accept y) <->
    S (length ds)<normal_whnf_rounds /\ PolicyImage.image x y.
Proof.
  split.
  - intros [f yes]. rewrite public in yes. destruct (_<?_) eqn:lt;[|discriminate].
    split;[now apply Nat.ltb_lt|exact (PolicyImage.sound pg yes)].
  - intros [fits out]. destruct (@PolicyImage.complete env ps g x y pg out) as [f [_ yes]].
    exists (S (S h)+f). rewrite public,(proj2 (Nat.ltb_lt _ _) fits).
    now replace (S (S h)+f-S (S h)) with f by lia.
Qed.
End Public.

Theorem halts env w ds n h ps g p t :
  decide env w=Some (ds,[n]) -> endpoint env n h -> program g (emit p t) ->
  core_supported env (emit p t)=true ->
  ((exists f y,whnf f env ps g (wrap w (emit p t))=Accept y) <->
    S (length ds)<normal_whnf_rounds /\ wh_halts (forget t)).
Proof.
  intros route get pg ok. rewrite <-(@PolicyTrace.reaches p t). split.
  - intros (f & y & hit).
    destruct (proj1 (@image env w ds n h ps g _ route get pg ok y) (ex_intro _ f hit))
      as [fits img]. split;[assumption|now exists y].
  - intros [fits [y hit]]. destruct (proj2 (@image env w ds n h ps g _ route get pg ok y)
      (conj fits hit)) as [f yes]. now exists f,y.
Qed.

Print Assumptions outside.
Print Assumptions subst.
Print Assumptions depth.
Print Assumptions beta.
Print Assumptions last.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
Print Assumptions image.
Print Assumptions halts.
