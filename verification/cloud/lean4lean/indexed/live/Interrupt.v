(** At a frozen definition a native callback can fire before beta.
    Use [Held n t] solely to make [Bare.trip] inspect this final call,
    even though [read env n] is None. An interruption needs one round at
    its position. Without one, the final definition needs two rounds. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadExact.
From Bridge Require Bare.
From Live Require Resume Suspend.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition bill p m f d y t a :=
  match a with
  | Some i=>Resume.alarm_response p m f i
  | None=>if (S d<?m) && enter (Bare.gate p d) f
          then Accept (instantiate_many y [t]) else Decline OutOfFuel
  end.

Lemma tick p m f d y t a :
  bill p (S m) f (S d) y t (option_map S a)=
  if enter p f then bill true m f d y t a else Decline OutOfFuel.
Proof.
  unfold bill,Resume.alarm_response. destruct a as [i|].
  - cbn [option_map Bare.gate]. destruct i,p,f as [|[|f]];
      cbn [Bare.gate enter];now rewrite ?andb_false_r.
  - destruct d,p,f as [|[|f]];cbn [Bare.gate enter];now rewrite ?andb_false_r.
Qed.

Definition answer m fuel ds y t a :=
  match a with
  | Some i=>if (i<?m) && (Bare.fee i<=?fuel)
            then Decline UnsupportedExpression else Decline OutOfFuel
  | None=>Suspend.answer m fuel ds y t
  end.

Lemma charge m f ds y t a :
  bill false m f (length ds) y t a=answer m (S f) ds y t a.
Proof. destruct a as [[|i]|],ds;reflexivity. Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma last p m f n t y x : Suspend.peek env n=Some y ->
  run m f (start p (wrap (n::t) x))=
    bill p m f 0 y (wrap t x) (Bare.trip env x (n::t) [] (Held n t)).
Proof.
  intro get. destruct (@Suspend.expose env n y get) as (_&fr&i&ty&h&j&b&a&hit).
  change (wrap (n::t) x) with (call n (wrap t x)).
  destruct m as [|m].
  - cbn [Bare.trip]. now destruct (Bare.hook _ _).
  - cbn [run_whnf_rounds Bare.trip].
    rewrite (@Bare.initial mode env ps g n i ty h _ hit f p _).
    destruct (Bare.hook n (wrap t x)).
    + unfold bill,Resume.alarm_response. cbn [Bare.gate]. now destruct (enter p f).
    + destruct m as [|m],p,f as [|[|f]];try reflexivity;now apply Suspend.beta.
Qed.

Theorem rounds w ds n t y : path env w ds (n::t) -> Suspend.peek env n=Some y ->
  forall m p f x,run m f (start p (wrap w x))=
    bill p m f (length ds) y (wrap t x) (Bare.trip env x w ds (Held n t)).
Proof.
  intros route get. remember (n::t) as r eqn:e in route.
  induction route as [r|h v u ds r read' route ih];intros m p f x.
  - subst r. now apply last.
  - change (wrap (h::v) x) with (call h (wrap v x)).
    cbn [Bare.trip tl length]. rewrite read'.
    destruct (@HeadStep.link env h u read') as (i & ty & hints & j & b & a & hit).
    destruct m as [|m].
    + destruct (Bare.hook _ _);[reflexivity|]. now destruct (Bare.trip _ _ _ _ _).
    + cbn [run_whnf_rounds]. rewrite (@Bare.initial mode env ps g h i ty hints _ hit f p _).
      destruct (Bare.hook h (wrap v x)).
      * unfold bill,Resume.alarm_response. cbn [Bare.gate]. now destruct (enter p f).
      * rewrite tick. destruct (enter p f);[|reflexivity].
        cbn [Syntax.bind]. rewrite HeadExact.beta_rounds,<-join. now apply ih.
Qed.

Theorem method w ds n t y x fuel :
  decide env w=Some (ds,n::t) -> Suspend.peek env n=Some y ->
  whnf_method (checker_mode mode fuel env ps) g (wrap w x)=
    answer (whnf_round_limit mode) fuel ds y (wrap t x) (Bare.trip env x w ds (Held n t)).
Proof.
  intros hit get. apply HeadDecision.finite_iff in hit as [route _].
  destruct fuel as [|f].
  - unfold answer,Suspend.answer. destruct (Bare.trip _ _ _ _ _) as [[|i]|];
      destruct ds,(_<?_);reflexivity.
  - rewrite <-charge. exact (@rounds w ds n t y route get _ false f x).
Qed.
End Run.

Definition response fuel env x ds y t a :=
  match fuel with
  | 0=>Decline OutOfFuel
  | S _=>if core_supported env x then answer normal_whnf_rounds fuel ds y t a
         else Decline UnsupportedExpression
  end.

Theorem public env w ds n t y x fuel ps g :
  decide env w=Some (ds,n::t) -> Suspend.peek env n=Some y ->
  whnf fuel env ps g (wrap w x)=
    response fuel env x ds y (wrap t x) (Bare.trip env x w ds (Held n t)).
Proof.
  intros hit get. destruct fuel as [|f];[reflexivity|].
  unfold whnf,checker,response. rewrite HeadExact.supported.
  destruct (core_supported env x);[|reflexivity].
  exact (@method NormalReduction env ps g w ds n t y x (S f) hit get).
Qed.

Theorem accepted env w ds n t y x fuel ps g r :
  decide env w=Some (ds,n::t) -> Suspend.peek env n=Some y ->
  (whnf fuel env ps g (wrap w x)=Accept r <->
   core_supported env x=true /\ Bare.trip env x w ds (Held n t)=None /\
   S (length ds)<normal_whnf_rounds /\ HeadExact.price ds<=fuel /\
   r=instantiate_many y [wrap t x]).
Proof.
  intros hit get. rewrite (@public env w ds n t y x fuel ps g hit get).
  destruct fuel as [|f].
  - split;[discriminate|]. intros (_&_&_&low&_). destruct ds;cbn [HeadExact.price] in low;lia.
  - unfold response. destruct (core_supported env x);
      [|split;[discriminate|intros [bad _];discriminate]].
    destruct (Bare.trip _ _ _ _ _) as [i|].
    + cbn [answer]. split;[destruct (_ && _);discriminate|intros (_ & bad & _);discriminate].
    + unfold answer,Suspend.answer. rewrite <-Nat.ltb_lt,<-Nat.leb_le.
      destruct (_<?_),(_<=?_);cbn [andb];split;intuition congruence.
Qed.

Theorem interrupted env w ds n t y x fuel ps g :
  decide env w=Some (ds,n::t) -> Suspend.peek env n=Some y ->
  (whnf fuel env ps g (wrap w x)=Decline UnsupportedExpression <->
   0<fuel /\ (core_supported env x=false \/
     exists i,Bare.trip env x w ds (Held n t)=Some i /\
       i<normal_whnf_rounds /\ Bare.fee i<=fuel)).
Proof.
  intros hit get. rewrite (@public env w ds n t y x fuel ps g hit get).
  destruct fuel as [|f];[split;[discriminate|intros [bad _];lia]|].
  unfold response. destruct (core_supported env x);
    [|split;[intro;split;[lia|now left]|reflexivity]].
  destruct (Bare.trip _ _ _ _ _) as [i|].
  - cbn [answer]. split.
    + destruct (_ && _) eqn:e;[|discriminate]. intro. split;[lia|].
      right. exists i. split;[reflexivity|].
      now rewrite <-Nat.ltb_lt,<-Nat.leb_le,<-andb_true_iff.
    + intros [_ [bad|(j & e & small & low)]];[discriminate|]. injection e as <-.
      now rewrite (proj2 (Nat.ltb_lt _ _) small),(proj2 (Nat.leb_le _ _) low).
  - unfold answer,Suspend.answer. split;[destruct (_ && _);discriminate|].
    intros [_ [bad|(j & bad & _)]];discriminate.
Qed.

Print Assumptions tick.
Print Assumptions charge.
Print Assumptions last.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
Print Assumptions accepted.
Print Assumptions interrupted.
