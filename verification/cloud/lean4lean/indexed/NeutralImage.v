(** A mixed first-visible dictionary either passes the argument to
    the local evaluator, or exposes the exact residual application.
    Running out of rounds is a third possible observation. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomView PrefixMatchAlias SeedTower ComposeData PickTable NeutralRead NeutralCost.
From Joint Require PickRun PolicyImage PolicyTrace ComposeImage NeutralRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition target ns (r:word) x y :=
  match r with []=>PolicyImage.image x y | _::_=>y=calls ns r x end.

Section Eval.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (xs:rows)
  (w:word) (d:nat) (r:word).
Hypotheses (sel:accept ns a env=Some xs) (ok:below (length xs) w)
  (summary:plan (costs xs) w=(d,r)).
Variables (ps:list name) (g:context) (x:expr).
Hypothesis pg:program g x.

Lemma entry f : core_supported env x=true -> whnf (S f) env ps g (calls ns w x)=
  NeutralRun.result_at ns env ps g x d r normal_whnf_rounds f.
Proof.
  intro support.
  assert (safe:core_supported env (calls ns w x)=true).
  { clear ok summary. induction w as [|i rest ih];[exact support|exact ih]. }
  unfold whnf. rewrite safe.
  exact (@NeutralRun.method ns a env xs w d r NormalReduction ps g x f sel ok summary pg).
Qed.

Theorem output y : core_supported env x=true ->
  ((exists f,whnf f env ps g (calls ns w x)=Accept y) <->
    d<normal_whnf_rounds /\ target ns r x y).
Proof.
  intro support. split.
  - intros [[|f] yes];[discriminate|]. rewrite (entry f support) in yes.
    destruct r as [|i rest];cbn [NeutralRun.result_at] in yes;try unfold ComposeImage.answer in yes;
      destruct ((_<=?_) && (_<?_)) eqn:budget;try discriminate;
      rewrite andb_true_iff,Nat.ltb_lt in budget;split;[tauto| |tauto|].
    + exact (PolicyImage.sound pg yes).
    + injection yes. cbn [target]. auto.
  - intros [fits result]. pose proof entry as begin. destruct r as [|i rest].
    + destruct result as [path normal]. destruct (count_path path) as [n steps].
      exists (S (n+2)). rewrite begin by exact support.
      assert (cheap:ComposeImage.need d<=n+2) by (destruct d as [|[|k]];cbn [ComposeImage.need];lia).
      cbn [NeutralRun.result_at]. unfold ComposeImage.answer.
      rewrite (proj2 (Nat.leb_le _ _) cheap),(proj2 (Nat.ltb_lt _ _) fits).
      apply (core_complete _ _ pg steps normal). destruct d;lia.
    + cbn [target] in result. subst y. exists 3.
      rewrite begin by exact support. cbn [NeutralRun.result_at].
      rewrite (proj2 (Nat.ltb_lt _ _) fits). now destruct d.
Qed.

Lemma outcomes f : core_supported env x=true ->
  whnf f env ps g (calls ns w x)=Decline OutOfFuel \/
  exists y,whnf f env ps g (calls ns w x)=Accept y.
Proof.
  intro support. destruct f as [|f];[now left|]. rewrite entry by exact support.
  destruct r;cbn [NeutralRun.result_at];try unfold ComposeImage.answer;
    destruct ((_<=?_) && (_<?_));try solve [left;reflexivity|right;eexists;reflexivity].
  destruct (@core_sound env ps g (match d with 0=>S f|_=>f end) x pg)
    as [fail|(y & hit & _)];[now left|right;now exists y].
Qed.
End Eval.

Section Labelled.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (xs:rows)
  (w:word) (d:nat) (r:word).
Hypotheses (sel:accept ns a env=Some xs) (ok:below (length xs) w)
  (summary:plan (costs xs) w=(d,r)).
Variables (ps:list name) (g:context) (p:nat->expr) (t:tm Arrows.tree).
Hypotheses (pg:program g (emit p t)) (support:core_supported env (emit p t)=true).
Local Abbreviation input := (calls ns w (emit p t)).

Theorem image y :
  (exists f,whnf f env ps g input=Accept y) <->
    d<normal_whnf_rounds /\
    match r with
    | []=>exists u,VRTClosure labelled_wh t u /\ y=emit p u /\ forall v,~wh_step (forget u) v
    | _::_=>y=calls ns r (emit p t)
    end.
Proof.
  rewrite (@output ns a env xs w d r sel ok summary ps g _ pg y support).
  destruct r;[|reflexivity]. unfold target,PolicyImage.image. rewrite raw_image.
  split.
  - intros [fits [[u [path ->]] normal]]. split;[assumption|].
    exists u. rewrite <-raw_normal. auto.
  - intros [fits (u & path & -> & normal)]. split;[assumption|].
    exact (conj (ex_intro _ u (conj path eq_refl)) (proj2 (raw_normal p u) normal)).
Qed.

Theorem halts :
  (exists f y,whnf f env ps g input=Accept y) <->
  d<normal_whnf_rounds /\ (r<>[] \/ wh_halts (forget t)).
Proof.
  rewrite <-(@PolicyTrace.reaches p t). split.
  - intros [f [y yes]]. destruct (proj1 (@output ns a env xs w d r sel ok summary ps g _ pg y support)
      (ex_intro _ f yes)) as [fits result]. split;[assumption|].
    destruct r;[right;now exists y|left;discriminate].
  - intros [fits cases]. assert (result:exists y,target ns r (emit p t) y).
    { destruct r;[destruct cases as [bad|valid];[congruence|exact valid]|eexists;reflexivity]. }
    destruct result as [y hit]. destruct (proj2 (@output ns a env xs w d r sel ok summary ps g _ pg y support)
      (conj fits hit)) as [f yes]. now exists f,y.
Qed.

Theorem exhausted :
  (forall f,whnf f env ps g input=Decline OutOfFuel) <->
  normal_whnf_rounds<=d \/ (r=[] /\ ~wh_halts (forget t)).
Proof.
  assert (no: (forall f,whnf f env ps g input=Decline OutOfFuel) <->
    ~(exists f y,whnf f env ps g input=Accept y)).
  { split.
    - intros fail [f [y hit]]. specialize (fail f). congruence.
    - intros never f. destruct (@outcomes ns a env xs w d r sel ok summary ps g _ pg f support)
        as [bad|[y yes]];[exact bad|exfalso;apply never;now exists f,y]. }
  rewrite no,halts. generalize normal_whnf_rounds. intro m.
  destruct (lt_dec d m) as [room|late].
  - destruct r.
    + assert (~ ([]:word)<>[]) by auto. intuition lia.
    + split;[intro bad;exfalso;apply bad;split;[assumption|left;discriminate]|intros [high|[eq _]];[lia|discriminate]].
  - split;[intros;left;lia|intros _ [bad _];lia].
Qed.
End Labelled.
Print Assumptions entry.
Print Assumptions output.
Print Assumptions outcomes.
Print Assumptions image.
Print Assumptions halts.
Print Assumptions exhausted.
