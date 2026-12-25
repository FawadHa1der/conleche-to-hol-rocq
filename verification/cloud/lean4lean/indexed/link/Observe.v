(** Partial classifier of public raw execution. The sole undecided
    case is an in-budget endpoint outside the forwarding language.
    Neither unvisited names nor unrelated declarations are inspected. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomView PrefixMatchAlias SeedTower ComposeData.
From Joint Require PolicyImage PolicyTrace BottomRawInfer Reduction Scott.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadExact HeadResult HeadDecision.
From Bridge Require Release.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Inductive observation :=
| Pass
| Hold (head:name) (tail:list name)
| Fail.

Definition inspect env (fits:bool) r :=
  if fits then
    match r:list name with
    | []=>Some Pass
    | n::t=>match read env n with
            | Some Terminal=>Some (Hold n t)
            | Some Absent=>Some Fail
            | _=>None end
    end
  else Some Fail.
Definition classify env w :=
  match decide env w with
  | None=>Some Fail
  | Some (ds,r)=>inspect env (length ds<?normal_whnf_rounds) r
  end.
Definition result_at obs x y :=
  match obs with
  | Pass=>PolicyImage.image x y
  | Hold n t=>y=wrap (n::t) x
  | Fail=>False
  end.

Lemma boundary env w : classify env w=None <->
  exists ds n t,decide env w=Some (ds,n::t) /\ length ds<normal_whnf_rounds /\
                read env n=None.
Proof.
  unfold classify. split.
  - destruct (decide env w) as [[ds r]|] eqn:view;[|discriminate].
    unfold inspect. destruct (Nat.ltb_spec (length ds) normal_whnf_rounds);[|discriminate].
    destruct r as [|n t];[discriminate|].
    pose proof (proj2 (proj1 (@HeadDecision.finite_iff env w ds _) view)) as endp.
    cbn [final] in endp. destruct (read env n) as [[| |u]|] eqn:get;try discriminate;[contradiction|].
    intros. exists ds,n,t. split;[reflexivity|now split].
  - intros (ds & n & t & -> & lt & get). unfold inspect.
    now rewrite (proj2 (Nat.ltb_lt _ _) lt),get.
Qed.

Theorem outputs env w obs ps g x y :
  classify env w=Some obs -> program g x -> core_supported env x=true ->
  ((exists f,whnf f env ps g (wrap w x)=Accept y) <-> result_at obs x y).
Proof.
  intros c pg ok. pose proof (Release.local_safe pg) as guard.
  unfold classify in c.
  destruct (decide env w) as [[ds r]|] eqn:route.
  - pose proof (proj1 (proj1 (@HeadDecision.finite_iff env w ds r) route)) as path.
    unfold inspect in c. destruct (Nat.ltb_spec (length ds) normal_whnf_rounds) as [fits|over].
    + destruct r as [|n t].
      * injection c as <-. rewrite (@Release.image env w ds ps g x route pg ok y).
        cbn [result_at]. tauto.
      * destruct (read env n) as [[| |u]|] eqn:get;try discriminate;injection c as <-.
        -- split;[|contradiction]. intros [f h].
           rewrite (@HeadResult.public env w ds _ (Missing n) path
             ltac:(cbn [HeadResult.stop];now rewrite get) f ps g x guard ok) in h.
           destruct (_ && _) in h;discriminate.
        -- split.
           ++ intros [f h]. rewrite (@HeadResult.public env w ds _ (Held n t) path
                ltac:(cbn [HeadResult.stop];now rewrite get) f ps g x guard ok) in h.
              destruct (_ && _) in h;[injection h as <-;reflexivity|discriminate].
           ++ cbn [result_at]. intros ->. exists 3.
              rewrite (@HeadResult.public env w ds _ (Held n t) path
                ltac:(cbn [HeadResult.stop];now rewrite get) 3 ps g x guard ok).
              rewrite (proj2 (Nat.ltb_lt _ _) fits). now destruct ds.
    + injection c as <-. split;[|contradiction]. intros [f h].
      rewrite (@HeadResult.timeout env w ds r path over f ps g x guard ok) in h. discriminate.
  - injection c as <-. split;[|contradiction]. intros [f h].
    apply HeadDecision.exact in route.
    rewrite (@HeadResult.diverges env w route f ps g x guard ok) in h. discriminate.
Qed.

Definition predicts obs (P:Prop) := match obs with Pass=>P | Hold _ _=>True | Fail=>False end.
Theorem halts env w obs ps g p t :
  classify env w=Some obs -> program g (emit p t) -> core_supported env (emit p t)=true ->
  ((exists f y,whnf f env ps g (wrap w (emit p t))=Accept y) <->
    predicts obs (wh_halts (forget t))).
Proof.
  intros c pg ok.
  assert (lift:predicts obs (wh_halts (forget t)) <->
    predicts obs (exists y,PolicyImage.image (emit p t) y)).
  { destruct obs;[symmetry;apply PolicyTrace.reaches|reflexivity|reflexivity]. }
  rewrite lift. split.
  - intros (f & y & yes). pose proof (proj1 (@outputs env w obs ps g _ y c pg ok)
      (ex_intro _ f yes)) as result.
    destruct obs;[now exists y|exact I|contradiction].
  - intro pred. assert (image:exists y,result_at obs (emit p t) y).
    { destruct obs;[exact pred|eexists;reflexivity|contradiction]. }
    destruct image as [y result]. destruct (proj2 (@outputs env w obs ps g _ y c pg ok)
      result) as [f yes]. now exists f,y.
Qed.

Section Probes.
Variables (env:environment) (w:list name) (colour:tm unit->tm Arrows.tree).
Hypothesis erase:forall t,forget (colour t)=t.
Definition succeeds t := exists f y,whnf f env [] empty_context (wrap w (body (colour t)))=Accept y.
Definition reflects := forall t,Arrows.scoped 0 t -> (succeeds t <-> wh_halts t).
Definition separates := succeeds Reduction.identity /\ ~succeeds Reduction.omega.

Lemma observes obs : classify env w=Some obs ->
  forall t,Arrows.scoped 0 t -> (succeeds t <-> predicts obs (wh_halts t)).
Proof.
  intros c t sc. assert (pg:program empty_context (body (colour t))).
  { exists 0,BottomWorld.bottom,(colour t). split;[intros i lt;lia|]. split;[|reflexivity].
    apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
    change (Arrows.scoped 0 (forget (colour t))). now rewrite erase. }
  unfold succeeds,body.
  rewrite (@halts env w obs [] empty_context BottomWorld.bottom (colour t) c pg
    (BottomRawInfer.support env (colour t))). now rewrite erase.
Qed.

Theorem probes obs : classify env w=Some obs ->
  (reflects <-> separates) /\ (separates <-> obs=Pass).
Proof.
  intro c. assert (id:Arrows.scoped 0 Reduction.identity) by (cbn;lia).
  assert (loop:Arrows.scoped 0 Reduction.omega) by (cbn;lia).
  assert (test:separates <-> obs=Pass).
  { unfold separates. rewrite (observes c id),(observes c loop).
    pose proof Scott.identity_halts. pose proof Scott.omega_never.
    destruct obs;cbn [predicts];intuition discriminate. }
  split;[|assumption]. split.
  - intro all. unfold separates. rewrite (all _ id),(all _ loop).
    exact (conj Scott.identity_halts Scott.omega_never).
  - intro sep. apply test in sep. subst obs. intros t sc. now apply (observes c).
Qed.

Theorem exact :
  classify env w=Some Pass <-> classify env w<>None /\ reflects.
Proof.
  split.
  - intro yes. split;[congruence|]. now rewrite (proj1 (probes yes)),(proj2 (probes yes)).
  - intros [c reflects']. destruct (classify env w) as [obs|] eqn:hit;[|contradiction].
    rewrite (proj1 (probes hit)),(proj2 (probes hit)) in reflects'. now subst obs.
Qed.
End Probes.

Print Assumptions boundary.
Print Assumptions outputs.
Print Assumptions halts.
Print Assumptions observes.
Print Assumptions probes.
Print Assumptions exact.
