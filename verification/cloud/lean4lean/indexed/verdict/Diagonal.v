(** Even the promise of an identical checker response at every fuel,
    over every executable table and for every expected arrow tree, does
    not suffice for an object-language halting classifier. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Observe LabelledProgram BottomWorld
  BottomView ArrowReader ArrowMachine Spectrum.
From Joint Require Scott.
From Canopy Require Cases Machine Classifier.
From Verdict Require Mask Check.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition profile n t := forall env T f,
  infer f env [] (ctx []) (body t)=Mask.result n f /\
  check f env [] (ctx []) (body t) (paint T)=Mask.result n f.
Definition specimen F U n t:=profile n t /\ forall T,Classifier.typed_at F U T t.
Definition decides F U env ps n d:=forall q a b,
  specimen F U n q -> specimen F U n a -> specimen F U n b ->
  (Classifier.ok env ps q ->
    (Classifier.ok env ps (Classifier.ask d q a b) <-> Classifier.ok env ps a)) /\
  (~Classifier.ok env ps q ->
    (Classifier.ok env ps (Classifier.ask d q a b) <-> Classifier.ok env ps b)).

Definition raw t:=label (fun _:unit=>Mask.a) t.
Definition box n t:=Mask.wrap n (raw t).
Definition erase t:=Arrows.app (Arrows.app (lam tt (lam tt (var 0)))
    (lam tt (Arrows.app (lam tt (var 0)) (var 0)))) t.

Lemma erase_box n t : forget (box n t)=erase t.
Proof.
  change (erase (forget (raw t))=erase t). unfold forget,raw. now rewrite roundtrip.
Qed.

Lemma closed n t : Arrows.scoped 0 t -> Arrows.scoped 0 (box n t).
Proof. intro sc. apply Mask.live. now apply scoped_label. Qed.

Lemma obs env ps n t : Arrows.scoped 0 t ->
  (Classifier.ok env ps (box n t) <-> wh_halts t).
Proof.
  intro sc. assert (st:Arrows.scoped 0 (raw t)) by (now apply scoped_label).
  replace t with (forget (raw t)) at 2 by (unfold forget,raw;now rewrite roundtrip).
  rewrite <-(@Classifier.obs env ps (raw t) st).
  unfold Classifier.ok,Machine.runs,box. split.
  - intros (f&y&ok).
    destruct (proj1 (@Mask.answers n env ps empty_context 0 (raw t) y ltac:(intros i bad;lia) st)
      (ex_intro _ f ok)) as [k done]. now exists k,y.
  - intros (f&y&ok).
    destruct (proj2 (@Mask.answers n env ps empty_context 0 (raw t) y ltac:(intros i bad;lia) st)
      (ex_intro _ f ok)) as [k done]. now exists k,y.
Qed.

Definition trap d:=lam tt
  (Scott.test d (erase (Arrows.app (var 0) (var 0))) (erase omega) (erase identity)).
Definition query d:=Arrows.app (trap d) (trap d).

Lemma scope d : Arrows.scoped 0 d -> Arrows.scoped 0 (query d).
Proof.
  intro sc. assert (h:Arrows.scoped 0 (trap d)).
  { unfold trap,Scott.test. split;[split;[split;[apply CBN.weaken;exact sc|cbn;intuition lia]|cbn;intuition lia]|cbn;intuition lia]. }
  exact (conj h h).
Qed.

Lemma step d : Arrows.scoped 0 d ->
  (wh_halts (query d) <-> wh_halts (Scott.test d (erase (query d)) (erase omega) (erase identity))).
Proof.
  intro sc. unfold query,trap. rewrite (Scott.wh_iff (wh_beta _ _)).
  unfold Scott.test,erase. cbn [Arrows.sub Nat.eqb]. rewrite (@CBN.sub_closed _ _ _ sc). reflexivity.
Qed.

Section Promise.
Context {F:VEnv} {high:bool} (h:Cases.regime F high) (U:nat)
  (env:environment) (ps:list name) (n:nat).

Lemma box_ok t : high=true -> Arrows.scoped 0 t -> specimen F U n (box n t).
Proof.
  intros pos sc. split;[intros e T f;exact (Mask.public n e [] (raw t) T f)|].
  intro T. exact (@Cases.all F high h U [] (box n t) T pos (closed n sc)).
Qed.

Theorem impossible d : high=true -> Arrows.scoped 0 d -> ~decides F U env ps n d.
Proof.
  intros pos hd test. set (q:=query (forget d)).
  pose proof (Classifier.forget_scope hd) as fd.
  assert (sq:Arrows.scoped 0 q) by exact (scope fd).
  assert (sa:Arrows.scoped 0 omega) by (cbn;lia).
  assert (sb:Arrows.scoped 0 identity) by (cbn;lia).
  specialize (test _ _ _ (box_ok pos sq) (box_ok pos sa) (box_ok pos sb)).
  pose proof (conj (conj (conj hd (closed n sq)) (closed n sa)) (closed n sb)) as call.
  rewrite (obs env ps n sq),(obs env ps n sa),(obs env ps n sb),
    (@Classifier.obs env ps (Classifier.ask d (box n q) (box n omega) (box n identity)) call) in test.
  change (forget (Classifier.ask d (box n q) (box n omega) (box n identity))) with
    (Scott.test (forget d) (forget (box n q)) (forget (box n omega)) (forget (box n identity))) in test.
  rewrite !erase_box in test. destruct test as [yes no].
  pose proof (step fd) as loop.
  assert (reject:~wh_halts q).
  { intro halts. exact (Scott.omega_never (proj1 (yes halts) (proj1 loop halts))). }
  exact (reject (proj2 loop (proj2 (no reject) Scott.identity_halts))).
Qed.

Theorem possible T : high=false -> decides F U env ps n (Classifier.choose T).
Proof.
  intros low q a b [_ tq] [_ ta] [_ tb].
  exact (@Classifier.possible F high h U env ps T low q a b (tq T) (ta T) (tb T)).
Qed.

Theorem iff_rank :
  (forall d,Arrows.scoped 0 d -> ~decides F U env ps n d) <-> at_number F 1.
Proof.
  rewrite <-(Cases.selector h). split;[|intros pos d sc;exact (impossible pos sc)].
  intro no. destruct (Bool.bool_dec high false) as [lo|ne];[|now destruct high].
  exfalso. exact (no (Classifier.choose Mask.a) ltac:(cbn;lia) (possible Mask.a lo)).
Qed.
End Promise.

Print Assumptions erase_box.
Print Assumptions closed.
Print Assumptions obs.
Print Assumptions scope.
Print Assumptions step.
Print Assumptions box_ok.
Print Assumptions impossible.
Print Assumptions possible.
Print Assumptions iff_rank.
