(** Equality of the indexed dynamic program and the independent
    named head decision. The entire residual is compared, including
    names below the first assumption. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable NeutralRead NeutralCost.
From Joint Require NeutralRaw MixedFast NeutralProbe MixedProbe.
From Front Require HeadScan HeadPath HeadResult HeadDecide HeadDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition spell ns := map (at_name ns).
Lemma wrap ns w x : HeadScan.wrap (spell ns w) x=calls ns w x.
Proof. induction w;[reflexivity|]. cbn [spell map HeadScan.wrap calls]. now rewrite IHw. Qed.

Section Dictionary.
Variables (ns:list name) (a:Arrows.tree) (env:environment).

Lemma forward i u : find_decl (at_name ns i) env=Some (node ns a i u) ->
  HeadScan.read env (at_name ns i)=Some (HeadScan.Forward (spell ns u)).
Proof.
  intro hit. unfold HeadScan.read. rewrite hit.
  change (option_map HeadScan.Forward (HeadScan.parse (calls ns u (EBVar 0)))=Some (HeadScan.Forward (spell ns u))).
  now rewrite <-wrap,HeadScan.encode.
Qed.

Lemma terminal i : find_decl (at_name ns i) env=Some (ax ns a i) ->
  HeadScan.read env (at_name ns i)=Some HeadScan.Terminal.
Proof. intro hit. unfold HeadScan.read. now rewrite hit. Qed.

Lemma simulate w d r : NeutralCost.path ns a env w d r ->
  (match spell ns r with
   | []=>True
   | x::_=>HeadScan.read env x=Some HeadScan.Terminal
   end) /\
  exists ds,length ds=d /\ HeadPath.path env (spell ns w) ds (spell ns r).
Proof.
  induction 1 as [|i w hit|i w u d r hit _ _ [ends (ds & len & steps)]].
  - split;[exact I|exists [];split;constructor].
  - split;[exact (@terminal i hit)|exists [];split;constructor].
  - split;[assumption|]. exists (at_name ns i::ds). split;[now cbn;rewrite len|].
    eapply HeadPath.move;[exact (@forward i u hit)|].
    unfold spell in *. now rewrite map_app in steps.
Qed.

Theorem agreement xs w d r :
  NeutralRead.accept ns a env=Some xs -> below (length xs) w ->
  plan (costs xs) w=(d,r) ->
  (exists ds,length ds=d /\
    HeadDecide.decide env (spell ns w)=Some (ds,spell ns r)) /\
  match spell ns r with
  | []=>True
  | n::_=>HeadScan.read env n=Some HeadScan.Terminal
  end.
Proof.
  intros ok small price.
  destruct (simulate (@NeutralCost.exact ns a env xs w d r ok small price))
    as [ends (ds & len & steps)].
  split;[|assumption]. exists ds. split;[assumption|].
  apply HeadDecision.finite_iff. split;[assumption|].
  unfold HeadPath.final. destruct (spell ns r);[exact I|now rewrite ends].
Qed.

Theorem exact xs w ds rest :
  NeutralRead.accept ns a env=Some xs -> below (length xs) w ->
  HeadDecide.decide env (spell ns w)=Some (ds,rest) ->
  let '(d,r):=plan (costs xs) w in d=length ds /\ spell ns r=rest.
Proof.
  intros ok small yes. destruct (plan _ _) as [d r] eqn:plan'.
  destruct (@agreement xs w d r ok small plan') as [(es & len & answer) _].
  rewrite yes in answer. injection answer as -> ->. auto.
Qed.

Theorem all_rounds xs w d r :
  NeutralRead.accept ns a env=Some xs -> below (length xs) w ->
  plan (costs xs) w=(d,r) ->
  exists ds,length ds=d /\ forall k,HeadScan.scan env k (spell ns w)=
    if d<?k then match spell ns r with
      | []=>None
      | n::t=>Some (ds,HeadScan.Held n t)
      end
    else Some (firstn k ds,HeadScan.Spent).
Proof.
  intros ok small price.
  destruct (@agreement xs w d r ok small price) as [(ds & len & hit) ends].
  exists ds. split;[assumption|]. intro k. rewrite (@HeadDecision.bounded env _ _ _ hit k),len.
  destruct (d<?k);[|reflexivity]. destruct (spell ns r);[reflexivity|].
  cbn [HeadResult.stop]. now rewrite ends.
Qed.
End Dictionary.

Theorem invariant env names a xs w other b ys v d r e t :
  NeutralRead.accept names a env=Some xs -> below (length xs) w ->
  NeutralRead.accept other b env=Some ys -> below (length ys) v ->
  spell names w=spell other v ->
  plan (costs xs) w=(d,r) -> plan (costs ys) v=(e,t) ->
  d=e /\ spell names r=spell other t.
Proof.
  intros left sw right sv eq pw pv.
  destruct (@agreement names a env xs w d r left sw pw) as [(ds & len & hit) _].
  rewrite eq in hit. pose proof (@exact other b env ys v _ _ right sv hit) as both.
  rewrite pv in both. destruct both. split;congruence.
Qed.

Theorem inferred env rs names f p a w out :
  MixedFast.run env rs names f=Some (p,a,w,out) ->
  let ns:=NeutralRaw.names p rs in
  exists xs ds d r,
    NeutralRead.accept ns a out=Some xs /\ plan (costs xs) w=(d,r) /\
    HeadDecide.decide out names=Some (ds,spell ns r) /\ length ds=d.
Proof.
  intro hit. destruct (@MixedProbe.link env rs names f p a w out hit) as [[form [check small]] back].
  destruct (@NeutralProbe.installed f p a env rs out
     (proj2 (@NeutralRaw.exact f p a env rs out) (conj form check))) as [xs read].
  pose proof read as witness. apply NeutralRead.slice in witness as [_ [len _]].
  rewrite <-len in small. destruct (plan (costs xs) w) as [d r] eqn:bill.
  destruct (@agreement _ a out xs w d r read small bill) as [(ds & size & ans) _].
  unfold spell in ans. rewrite back in ans. exists xs,ds,d,r. auto.
Qed.

Print Assumptions wrap.
Print Assumptions forward.
Print Assumptions terminal.
Print Assumptions simulate.
Print Assumptions agreement.
Print Assumptions exact.
Print Assumptions all_rounds.
Print Assumptions invariant.
Print Assumptions inferred.
