(** From the unbounded path specification to every bounded scan and
    to LeanPort's actual weak-head result. The last inspected name
    needs a round of its own after all forwarding steps. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadPath HeadStep HeadExact.
From Front Require HeadPump.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition stop env r :=
  match r:list name with
  | []=>None
  | n::t=>match read env n with
    | Some Terminal=>Some (Held n t)
    | Some Absent=>Some (Missing n)
    | _=>None
    end
  end.

Section Table.
Variable env:environment.
Lemma late w ds r : path env w ds r -> final env r ->
  forall m,length ds<m ->
  scan env m w=option_map (fun z=>(ds,z)) (stop env r).
Proof.
  induction 1 as [w|n t u ds r get sub ih];intros done [|m] lt;cbn [length] in lt;try lia.
  - destruct w as [|n t];[reflexivity|]. cbn [scan stop final] in *.
    destruct (read env n) as [[| |u]|];try reflexivity;contradiction.
  - cbn [scan]. rewrite get,(ih done m ltac:(lia)). destruct (stop env r);reflexivity.
Qed.

Theorem finite w ds r : correct env w (Some (ds,r)) ->
  forall m,scan env m w=
    if length ds<?m then option_map (fun z=>(ds,z)) (stop env r)
    else Some (firstn m ds,Spent).
Proof.
  intros [route done] m. destruct (Nat.ltb_spec (length ds) m).
  - now apply (late route done).
  - now apply (HeadPump.cut route).
Qed.

Lemma conclusive r z : stop env r=Some z -> final env r /\ z<>Spent.
Proof.
  destruct r as [|n t];[discriminate|]. cbn [stop final].
  destruct (read env n) as [[| |u]|];try discriminate;
    intro eq;injection eq as <-;split;first [exact I|discriminate].
Qed.

Lemma excludes w ds r : correct env w (Some (ds,r)) -> ~infinite env w.
Proof.
  intros good inf. destruct (inf (S (length ds))) as [xs hit].
  rewrite (finite good) in hit. rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)) in hit.
  destruct (stop env r) as [z|] eqn:e;[|discriminate].
  injection hit as _ eq. exact (proj2 (conclusive _ e) eq).
Qed.

Lemma unique w ds r : path env w ds r -> final env r ->
  forall es s,path env w es s -> final env s -> ds=es /\ r=s.
Proof.
  induction 1 as [w|n t u ds r get sub ih];intros done es s second last.
  - inversion second as [|n t u vs b get];subst;[auto|].
    cbn [final] in done. now rewrite get in done.
  - inversion second as [|j tail v vs b hit rest];subst.
    + cbn [final] in last. now rewrite get in last.
    + rewrite get in hit. injection hit as <-.
      destruct (ih done _ _ rest last) as [-> ->]. auto.
Qed.

Theorem deterministic w left right :
  correct env w left -> correct env w right -> left=right.
Proof.
  destruct left as [[ds r]|],right as [[es s]|];intros one two.
  - destruct (unique (proj1 one) (proj2 one) (proj1 two) (proj2 two)) as [-> ->]. reflexivity.
  - exfalso. exact (excludes one two).
  - exfalso. exact (excludes two one).
  - reflexivity.
Qed.

Lemma spent w ds : scan env normal_whnf_rounds w=Some (ds,Spent) ->
  forall fuel ps g x,safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap w x)=Decline OutOfFuel.
Proof.
  intros run fuel ps g x guard ok. rewrite (@HeadExact.public env w _ _ run fuel ps g x guard).
  destruct fuel;[reflexivity|]. unfold public_result. rewrite ok. destruct (price _<=?_);reflexivity.
Qed.

Theorem diverges w : correct env w None ->
  forall fuel ps g x,safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap w x)=Decline OutOfFuel.
Proof.
  intro inf. destruct (inf normal_whnf_rounds) as [ds hit]. exact (@spent w ds hit).
Qed.

Theorem timeout w ds r : path env w ds r -> normal_whnf_rounds<=length ds ->
  forall fuel ps g x,safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap w x)=Decline OutOfFuel.
Proof.
  intros route long. exact (@spent w _ (HeadPump.cut route long)).
Qed.

Theorem public w ds r z : path env w ds r -> stop env r=Some z ->
  forall fuel ps g x,safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap w x)=
    if (length ds<?normal_whnf_rounds) && (price ds<=?fuel)
    then answer x z else Decline OutOfFuel.
Proof.
  intros route finish fuel ps g x guard ok.
  destruct (Nat.ltb_spec (length ds) normal_whnf_rounds) as [short|long].
  - pose proof (late route (proj1 (conclusive _ finish)) short) as hit.
    rewrite finish in hit. rewrite (@HeadExact.public env w ds z hit fuel ps g x guard).
    destruct fuel;[destruct ds;reflexivity|]. unfold public_result. now rewrite ok.
  - exact (@timeout w ds r route long fuel ps g x guard ok).
Qed.

Corollary held w ds n t : path env w ds (n::t) -> read env n=Some Terminal ->
  forall fuel ps g x,safe x -> core_supported env x=true ->
  (whnf fuel env ps g (wrap w x)=Accept (wrap (n::t) x) <->
    length ds<normal_whnf_rounds /\ price ds<=fuel).
Proof.
  intros route get fuel ps g x guard ok.
  rewrite (@public w ds _ (Held n t) route ltac:(cbn [stop];now rewrite get) fuel ps g x guard ok).
  rewrite <-Nat.ltb_lt,<-Nat.leb_le,<-andb_true_iff.
  destruct (_ && _);split;try reflexivity;discriminate.
Qed.

Corollary missing w ds n t : path env w ds (n::t) -> read env n=Some Absent ->
  forall fuel ps g x,safe x -> core_supported env x=true ->
  (whnf fuel env ps g (wrap w x)=Reject UnknownConstant <->
    length ds<normal_whnf_rounds /\ price ds<=fuel).
Proof.
  intros route get fuel ps g x guard ok.
  rewrite (@public w ds _ (Missing n) route ltac:(cbn [stop];now rewrite get) fuel ps g x guard ok).
  rewrite <-Nat.ltb_lt,<-Nat.leb_le,<-andb_true_iff.
  destruct (_ && _);split;try reflexivity;discriminate.
Qed.
End Table.

(** No scan result is required at the endpoint. This also handles
    an exposed argument or an unsupported declaration. Retain the
    pending beta step, as the last delta consumed its own round. *)
Section Continuation.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context)
  (f:nat) (x:expr).
Hypothesis guard:safe x.
Local Abbreviation run m := (run_whnf_rounds m (step mode env ps g f)).

Lemma resume w ds r : path env w ds r -> 2<=f ->
  forall m p,run m (start p (wrap w x))=
    run (m-length ds) (start (ready p ds) (wrap r x)).
Proof.
  intros route deep. induction route as [w|n t u ds r get sub ih].
  - intros m p. rewrite Nat.sub_0_r. reflexivity.
  - intros [|m] p;[reflexivity|].
    destruct (@link env n u get) as (i & ty & h & j & b & a & hit).
    change (wrap (n::t) x) with (call n (wrap t x)).
    cbn [run_whnf_rounds].
    rewrite (@first mode env ps g n i ty h _ hit f p _ (safe_tail t guard)).
    assert (gate:enter p f=true) by (destruct p;apply Nat.leb_le;lia).
    rewrite gate. cbn [Syntax.bind]. rewrite beta_rounds,<-join,ih.
    destruct ds;reflexivity.
Qed.

Theorem method w ds r : path env w ds r -> 2<=f ->
  whnf_method (checker_mode mode (S f) env ps) g (wrap w x)=
    run (whnf_round_limit mode-length ds) (start (ready false ds) (wrap r x)).
Proof.
  intros route deep. exact (@resume w ds r route deep (whnf_round_limit mode) false).
Qed.

Theorem diverges_method w : correct env w None ->
  whnf_method (checker_mode mode (S f) env ps) g (wrap w x)=Decline OutOfFuel.
Proof.
  intro inf. destruct (inf (whnf_round_limit mode)) as [ds hit].
  rewrite (@HeadExact.method mode env ps g f x guard w ds Spent hit).
  unfold outcome. destruct (enter _ _);reflexivity.
Qed.
End Continuation.

Theorem resume_public env w ds r : path env w ds r ->
  forall f ps g x,2<=f -> safe x -> core_supported env x=true ->
  whnf (S f) env ps g (wrap w x)=
    run_whnf_rounds (normal_whnf_rounds-length ds) (step NormalReduction env ps g f)
      (start (ready false ds) (wrap r x)).
Proof.
  intros route f ps g x deep guard ok. unfold whnf,checker. rewrite supported,ok.
  exact (@method NormalReduction env ps g f x guard w ds r route deep).
Qed.

Print Assumptions late.
Print Assumptions finite.
Print Assumptions conclusive.
Print Assumptions excludes.
Print Assumptions unique.
Print Assumptions deterministic.
Print Assumptions spent.
Print Assumptions diverges.
Print Assumptions timeout.
Print Assumptions public.
Print Assumptions held.
Print Assumptions missing.
Print Assumptions resume.
Print Assumptions method.
Print Assumptions diverges_method.
Print Assumptions resume_public.
