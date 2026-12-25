(** Exact execution for each conclusive scan. No typing, common
    domain, closed table, admission or acyclicity premise. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition answer x z : result expr :=
  match z with
  | Held n t=>Accept (wrap (n::t) x)
  | Missing _=>Reject UnknownConstant
  | Spent=>Decline OutOfFuel
  end.
Definition ready (p:bool) (ds:list name) := match ds with []=>p | _::_=>true end.
Definition outcome p f ds z x :=
  if enter (ready p ds) f then answer x z else Decline OutOfFuel.

Section Evaluation.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context)
  (f:nat) (x:expr).
Hypothesis guard:safe x.
Local Abbreviation next := (step mode env ps g f).
Local Abbreviation run k := (run_whnf_rounds k next).

Lemma beta_rounds m j b a u t :
  run m (EApp (ELam j b a (wrap u (EBVar 0))) t)=run m (start true (wrap u t)).
Proof. destruct m;[reflexivity|]. cbn [run_whnf_rounds]. now rewrite after. Qed.

Theorem exact m w ds z : scan env m w=Some (ds,z) ->
  forall p,run m (start p (wrap w x))=outcome p f ds z x.
Proof.
  induction m as [|m ih] in w,ds,z|-*.
  - intro ok. injection ok as <- <-. intro p. unfold outcome. destruct (enter _ _);reflexivity.
  - destruct w as [|n t];[discriminate|]. cbn [scan].
    change (wrap (n::t) x) with (call n (wrap t x)).
    destruct (read env n) as [[| |u]|] eqn:get;[| | |discriminate].
    + intro ok. injection ok as <- <-. intro p. cbn [run_whnf_rounds].
      rewrite (@miss mode env ps g n _ f p (@absent env n get)).
      unfold outcome. cbn [ready]. destruct (enter p f);reflexivity.
    + destruct (@held env n get) as (i & ty & h & hit).
      intro ok. injection ok as <- <-. intro p. cbn [run_whnf_rounds].
      rewrite (@first mode env ps g n i ty h None hit f p _ (safe_tail t guard)).
      unfold outcome. cbn [ready]. destruct (enter p f);reflexivity.
    + destruct (@link env n u get) as (i & ty & h & j & b & a & hit).
      destruct (scan env m (u++t)) as [[xs last]|] eqn:sub;[|discriminate].
      intro ok. injection ok as <- <-. intro p. cbn [run_whnf_rounds].
      rewrite (@first mode env ps g n i ty h _ hit f p _ (safe_tail t guard)).
      destruct (enter p f) eqn:en.
      * cbn [Syntax.bind]. rewrite beta_rounds,<-join,(ih _ _ _ sub true).
        now destruct xs.
      * unfold outcome. destruct p,f as [|[|k]];try reflexivity;discriminate.
Qed.

Theorem method w ds z : scan env (whnf_round_limit mode) w=Some (ds,z) ->
  whnf_method (checker_mode mode (S f) env ps) g (wrap w x)=outcome false f ds z x.
Proof. intro yes. exact (@exact _ _ _ _ yes false). Qed.
End Evaluation.

Lemma supported w x env : core_supported env (wrap w x)=core_supported env x.
Proof. induction w;[reflexivity|]. exact IHw. Qed.

Definition price (ds:list name) := match ds with []=>2 | _::_=>3 end.
Definition public_result env fuel ds z x : result expr :=
  match fuel with
  | 0=>Decline OutOfFuel
  | S _=>if core_supported env x then
           if price ds<=?fuel then answer x z else Decline OutOfFuel
         else Decline UnsupportedExpression
  end.

Theorem public env w ds z :
  scan env normal_whnf_rounds w=Some (ds,z) ->
  forall fuel ps g x,safe x ->
  whnf fuel env ps g (wrap w x)=public_result env fuel ds z x.
Proof.
  intros hit [|k] ps g x guard;[reflexivity|].
  unfold whnf,checker. rewrite supported,(@method NormalReduction env ps g k x guard w ds z hit).
  destruct ds;reflexivity.
Qed.

Theorem unchanged env w ds z :
  scan env normal_whnf_rounds w=Some (ds,z) ->
  forall other,(forall n,In n (observed ds z) -> read other n=read env n) ->
  forall fuel ps g ps' g' x,safe x -> core_supported env x=core_supported other x ->
  whnf fuel env ps g (wrap w x)=whnf fuel other ps' g' (wrap w x).
Proof.
  intros hit other agree fuel ps g ps' g' x guard eq.
  rewrite (@public env w ds z hit fuel ps g x guard),(@public other w ds z (@replay env _ w ds z hit other agree) fuel ps' g' x guard).
  unfold public_result. now rewrite eq.
Qed.

Theorem withheld env m w ds n t :
  scan env m w=Some (ds,Held n t) -> length ds<normal_whnf_rounds ->
  forall fuel ps g x,safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap w x)=
    if price ds<=?fuel then Accept (wrap (n::t) x) else Decline OutOfFuel.
Proof.
  intros hit small fuel ps g x guard ok.
  pose proof (@stable env m w ds _ hit ltac:(discriminate) normal_whnf_rounds) as full.
  rewrite (proj2 (Nat.ltb_lt _ _) small) in full.
  rewrite (@public env w ds _ full fuel ps g x guard). destruct fuel;[destruct ds;reflexivity|].
  unfold public_result. now rewrite ok.
Qed.

Theorem divergence env n u : read env n=Some (Forward (n::u)) ->
  forall fuel ps g t x,safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap (n::t) x)=Decline OutOfFuel.
Proof.
  intros get fuel ps g t x guard ok.
  rewrite (@public env _ _ _ (@loop env n u get normal_whnf_rounds t) fuel ps g x guard).
  destruct fuel;[reflexivity|]. unfold public_result. rewrite ok.
  destruct (price _ <=? _);reflexivity.
Qed.

Print Assumptions beta_rounds.
Print Assumptions exact.
Print Assumptions method.
Print Assumptions supported.
Print Assumptions public.
Print Assumptions unchanged.
Print Assumptions withheld.
Print Assumptions divergence.
