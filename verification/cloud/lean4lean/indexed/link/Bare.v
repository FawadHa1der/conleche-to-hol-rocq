(** When a forwarding path holds a payload, even a bare constant can be
    passed without reducing it. The two native callbacks can interrupt
    the path, but only at a call with that bare payload as immediate
    argument. Count the first such interruption, including the terminal. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadPath HeadStep HeadExact.
From Front Require HeadResult.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition hook n t :=
  match t with
  | EConst _ _=>name_eqb n core_reduce_bool_name || name_eqb n core_reduce_nat_name
  | _=>false
  end.
Lemma native_test n t :
  core_reduce_native (call n t)=if hook n t then Decline UnsupportedExpression else Accept None.
Proof. destruct t;reflexivity. Qed.
Lemma immediate n u x : hook n (wrap u x)=true <->
  u=[] /\ (exists m us,x=EConst m us) /\
  (n=core_reduce_bool_name \/ n=core_reduce_nat_name).
Proof.
  destruct u as [|j tail];[|split;[discriminate|intros [bad _];discriminate]].
  cbn [wrap]. split.
  - destruct x;try discriminate. cbn [hook]. rewrite orb_true_iff.
    intros [hit|hit];apply name_eqb_eq in hit;split;[|split| |split];eauto.
  - intros [_ [(m & us & ->) [-> | ->]]];cbn [hook];rewrite name_eqb_refl;now rewrite ?orb_true_r.
Qed.

(** A zero-based position in the list of forwarding calls followed by
    the terminal. A missing lookup precedes the hook. A spent budget
    does not inspect the next head. *)
Fixpoint trip env x (w ds:list name) (z:finish) : option nat :=
  match ds with
  | []=>match z with
    | Held n t=>if hook n (wrap t x) then Some 0 else None
    | _=>None end
  | n::rest=>let t:=tl w in
    if hook n (wrap t x) then Some 0 else
    match read env n with
    | Some (Forward u)=>option_map S (trip env x (u++t) rest z)
    | _=>None end
  end.

Lemma limit env x w ds z i : trip env x w ds z=Some i -> i<=length ds.
Proof.
  induction ds as [|n ds ih] in w,i|-*.
  - cbn [trip]. destruct z;try discriminate. destruct (hook _ _);[|discriminate].
    intro h. injection h as <-. constructor.
  - cbn [trip length]. destruct (hook _ _);[intro h;injection h as <-;lia|].
    destruct (read env n) as [[| |u]|];try discriminate.
    destruct (trip _ _ _ _ _) eqn:e;[|discriminate]. intro h. injection h as <-.
    now apply le_n_S,ih with (w:=u++tl w).
Qed.

Lemma no_hooks env x w ds z : safe x -> trip env x w ds z=None.
Proof.
  intro guard. assert (ok:forall n t,hook n (wrap t x)=false).
  { intros n t. pose proof (safe_tail t guard n) as e. rewrite native_test in e.
    destruct (hook _ _);congruence. }
  induction ds as [|n ds ih] in w|-*.
  - destruct z;cbn [trip];now rewrite ?ok.
  - cbn [trip]. rewrite ok. destruct (read env n) as [[| |u]|];try reflexivity.
    now rewrite ih.
Qed.

Definition delay (ds:list name) (a:option nat) :=
  match a with Some i=>i | None=>length ds end.
Definition gate (p:bool) k := match k with 0=>p | S _=>true end.
Definition report x z (a:option nat) : result expr :=
  match a with Some _=>Decline UnsupportedExpression | None=>answer x z end.
Definition bill p m f ds x z a :=
  let k:=delay ds a in
  if (k<?m) && enter (gate p k) f then report x z a else Decline OutOfFuel.

Lemma tick p m f n ds x z a :
  bill p (S m) f (n::ds) x z (option_map S a)=
  if enter p f then bill true m f ds x z a else Decline OutOfFuel.
Proof.
  unfold bill. replace (delay (n::ds) (option_map S a)) with (S (delay ds a)) by now destruct a.
  replace (report x z (option_map S a)) with (report x z a) by now destruct a.
  destruct (delay ds a),p,f as [|[|k]];cbn [gate enter];now rewrite ?andb_false_r.
Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Section Row.
Variables (n i:name) (ty:expr) (h:reducibility_hints) (v:option expr).
Hypothesis hit:find_decl n env=Some (row i ty h v).
Lemma single f t :
  step mode env ps g (S f) (call n t)=
  if hook n t then Decline UnsupportedExpression else
  Accept (match v with None=>WhnfDone (call n t) | Some y=>WhnfContinue (EApp y t) end).
Proof.
  unfold step,whnf_round_step. rewrite (@rebuilt mode env ps g n i ty h v hit).
  cbn [Syntax.bind]. rewrite native_test. destruct (hook _ _);[reflexivity|].
  cbn [Syntax.bind]. rewrite (@native env g n i ty h v hit). cbn [Syntax.bind].
  unfold finish_whnf_unfold,core_unfold,call. cbn [core_spine].
  rewrite (@get env ps n i ty h v hit). destruct v;reflexivity.
Qed.

Lemma initial f p t :
  step mode env ps g f (start p (call n t))=
    if enter p f then
      if hook n t then Decline UnsupportedExpression else
        Accept (match v with None=>WhnfDone (call n t) | Some y=>WhnfContinue (EApp y t) end)
    else Decline OutOfFuel.
Proof.
  destruct f as [|k];[destruct p;reflexivity|].
  pose proof (single k t) as base. destruct p;[|exact base].
  destruct k as [|k];[reflexivity|].
  unfold step,whnf_round_step in *.
  change (whnf_core_step _ _ _ _ _ _ (start _ _)) with
    (whnf_core_step (checker_mode mode (S k) env ps) (S k) env ps false g (call n t)).
  rewrite (@rebuilt mode env ps g n i ty h v hit).
  rewrite (@rebuilt mode env ps g n i ty h v hit) in base. exact base.
Qed.
End Row.

Theorem rounds k w ds z : scan env k w=Some (ds,z) ->
  forall m p f x,(z=Spent -> m<=k) ->
  run_whnf_rounds m (step mode env ps g f) (start p (wrap w x))=
    bill p m f ds x z (trip env x w ds z).
Proof.
  induction k as [|k ih] in w,ds,z|-*.
  - intro ok. injection ok as <- <-. intros m p f x spent.
    replace m with 0 by (specialize (spent eq_refl);lia). reflexivity.
  - destruct w as [|n t];[discriminate|]. cbn [scan].
    destruct (read env n) as [[| |u]|] eqn:get;[| | |discriminate].
    + intro ok. injection ok as <- <-. intros [|m] p f x _;[reflexivity|].
      change (wrap (n::t) x) with (call n (wrap t x)). cbn [run_whnf_rounds].
      rewrite (@miss mode env ps g n _ f p (@absent env n get)).
      unfold bill. cbn [trip delay gate length]. destruct (enter p f);reflexivity.
    + intro ok. injection ok as <- <-. intros [|m] p f x _;[reflexivity|].
      destruct (@held env n get) as (i & ty & h & hit).
      change (wrap (n::t) x) with (call n (wrap t x)). cbn [run_whnf_rounds].
      rewrite (@initial n i ty h None hit f p _).
      cbn [trip]. destruct (hook n (wrap t x));unfold bill;cbn [delay gate length];
        destruct (enter p f);reflexivity.
    + destruct (@link env n u get) as (i & ty & h & j & b & a & hit).
      destruct (scan env k (u++t)) as [[xs last]|] eqn:sub;[|discriminate].
      intro ok. injection ok as <- <-. intros [|m] p f x spent.
      { unfold bill. now destruct (delay _ _). }
      change (wrap (n::t) x) with (call n (wrap t x)). cbn [run_whnf_rounds].
      rewrite (@initial n i ty h _ hit f p _).
      cbn [trip tl]. rewrite get. destruct (hook n (wrap t x)).
      * unfold bill. cbn [delay gate length]. destruct (enter p f);reflexivity.
      * rewrite tick. destruct (enter p f);[|reflexivity].
        cbn [Syntax.bind]. rewrite beta_rounds,<-join.
        apply ih with (w:=u++t) (ds:=xs) (z:=last);[exact sub|].
        intro eq. specialize (spent eq). lia.
Qed.
End Run.

Definition fee (k:nat) := match k with 0=>2 | S _=>3 end.
Definition response fuel env x ds z a :=
  match fuel with
  | 0=>Decline OutOfFuel
  | S _=>if core_supported env x then
      if (delay ds a<?normal_whnf_rounds) && (fee (delay ds a)<=?fuel)
      then report x z a else Decline OutOfFuel
    else Decline UnsupportedExpression
  end.

Theorem public env k w ds z : scan env k w=Some (ds,z) ->
  (z=Spent -> normal_whnf_rounds<=k) ->
  forall fuel ps g x,whnf fuel env ps g (wrap w x)=
    response fuel env x ds z (trip env x w ds z).
Proof.
  intros hit enough [|f] ps g x;[reflexivity|].
  unfold whnf,checker. rewrite supported.
  change (whnf_method (checker_mode NormalReduction (S f) env ps) g (wrap w x)) with
    (run_whnf_rounds normal_whnf_rounds (step NormalReduction env ps g f) (start false (wrap w x))).
  rewrite (@rounds NormalReduction env ps g k w ds z hit _ false f x enough).
  unfold response,bill. destruct (delay _ _);reflexivity.
Qed.

Theorem path_result env w ds r z : path env w ds r -> HeadResult.stop env r=Some z ->
  forall fuel ps g x,whnf fuel env ps g (wrap w x)=
    response fuel env x ds z (trip env x w ds z).
Proof.
  intros route done.
  destruct (@HeadResult.conclusive env r z done) as [final not_spent].
  pose proof (@HeadResult.late env w ds r route final (S (length ds))
    (Nat.lt_succ_diag_r _)) as hit. rewrite done in hit.
  exact (@public env (S (length ds)) w ds z hit (fun eq=>False_rect _ (not_spent eq))).
Qed.

Theorem held_iff env w ds n t : path env w ds (n::t) -> read env n=Some Terminal ->
  forall fuel ps g x,
    (whnf fuel env ps g (wrap w x)=Accept (wrap (n::t) x) <->
      core_supported env x=true /\ trip env x w ds (Held n t)=None /\
      length ds<normal_whnf_rounds /\ price ds<=fuel).
Proof.
  intros route get fuel ps g x.
  rewrite (@path_result env w ds _ (Held n t) route ltac:(cbn [HeadResult.stop];now rewrite get)).
  destruct fuel as [|f];[split;[discriminate|intros (_ & _ & _ & bad);destruct ds;cbn [price] in bad;lia]|].
  unfold response. destruct (core_supported env x);[|split;[discriminate|intros [bad _];discriminate]].
  destruct (trip _ _ _ _ _);[split;[destruct (_ && _);discriminate|intros (_ & bad & _);discriminate]|].
  cbn [delay report]. replace (price ds) with (fee (length ds)) by now destruct ds.
  rewrite <-Nat.ltb_lt,<-Nat.leb_le,<-andb_true_iff.
  destruct (_ && _);split;try reflexivity;try discriminate;intuition discriminate.
Qed.

Theorem interruption env w ds r z i x :
  path env w ds r -> HeadResult.stop env r=Some z -> core_supported env x=true ->
  trip env x w ds z=Some i ->
  forall fuel ps g,
  (whnf fuel env ps g (wrap w x)=Decline UnsupportedExpression <->
    i<normal_whnf_rounds /\ fee i<=fuel).
Proof.
  intros route done ok tripwire fuel ps g.
  rewrite (@path_result env w ds r z route done fuel ps g x),tripwire.
  destruct fuel as [|f].
  - split;[discriminate|]. intros [_ low]. destruct i;cbn [fee] in low;lia.
  - unfold response. rewrite ok. cbn [delay report].
    rewrite <-Nat.ltb_lt,<-Nat.leb_le,<-andb_true_iff.
    destruct (_ && _);split;try reflexivity;discriminate.
Qed.

(** Any further named call, even an unknown or malformed one,
    prevents all native callbacks along the prefix. *)
Theorem shield env w ds n t : path env w ds (n::t) -> read env n=Some Terminal ->
  forall j u fuel ps g x,
    whnf fuel env ps g (wrap (w++j::u) x)=
      response fuel env x ds (Held n (t++j::u)) None.
Proof.
  intros route get j u fuel ps g x.
  rewrite join,(@path_result env w ds _ (Held n t) route
    ltac:(cbn [HeadResult.stop];now rewrite get)).
  assert (guard:safe (wrap (j::u) x)) by (intros k;reflexivity).
  rewrite (@no_hooks env _ w ds (Held n t) guard).
  unfold response. rewrite supported. unfold report,answer.
  change (wrap (n::t++j::u) x) with (wrap ((n::t)++j::u) x). now rewrite join.
Qed.

Print Assumptions native_test.
Print Assumptions immediate.
Print Assumptions limit.
Print Assumptions no_hooks.
Print Assumptions tick.
Print Assumptions single.
Print Assumptions initial.
Print Assumptions rounds.
Print Assumptions public.
Print Assumptions path_result.
Print Assumptions held_iff.
Print Assumptions interruption.
Print Assumptions shield.
