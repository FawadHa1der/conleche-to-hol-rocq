(** A classifier consumes the program itself, then two branches of
    the same declared type. Its answer is observed only by public
    WHNF success. On the universal side a single branch pair defeats
    even a closed classifier without a typing certificate. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Observe LabelledProgram BottomWorld
  CallReader ArrowReader ArrowMachine Spectrum.
From Joint Require Scott BottomProgram.
From Canopy Require Fixed Cases Machine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition ask (d q a b:tm tree):=Arrows.app (Arrows.app (Arrows.app d q) a) b.
Definition choose (T:tree) := lam T (lam T (lam T (var 1))).
Definition signature T:=arr T (arr T (arr T T)).
Definition typed_at F U T t:=VHasType F U [] (labelled B t) (A T).
Definition ok env ps:=Machine.runs env ps empty_context.
Definition answers F U env ps T d:=forall q a b,
  typed_at F U T q -> typed_at F U T a -> typed_at F U T b ->
  (ok env ps q -> (ok env ps (ask d q a b) <-> ok env ps a)) /\
  (~ok env ps q -> (ok env ps (ask d q a b) <-> ok env ps b)).

Lemma obs env ps t : Arrows.scoped 0 t -> (ok env ps t <-> wh_halts (forget t)).
Proof.
  intro sc. exact (@halting env ps empty_context 0 bottom B t ltac:(intros i h;lia)
    sc (readable ps _)).
Qed.

Definition trap (d:tm unit) := lam tt (Scott.test d (Arrows.app (var 0) (var 0)) omega identity).
Definition diagonal d:=Arrows.app (trap d) (trap d).

Lemma closed d : Arrows.scoped 0 d -> Arrows.scoped 0 (diagonal d).
Proof.
  intro sc. assert (h:Arrows.scoped 0 (trap d)).
  { unfold trap,Scott.test. split;[split;[split;[apply CBN.weaken;exact sc|cbn;lia]|cbn;lia]|cbn;lia]. }
  exact (conj h h).
Qed.

Lemma unfold_trap d : Arrows.scoped 0 d ->
  (wh_halts (diagonal d) <-> wh_halts (Scott.test d (diagonal d) omega identity)).
Proof.
  intro sc. unfold diagonal,trap. rewrite (Scott.wh_iff (wh_beta _ _)).
  unfold Scott.test. cbn [Arrows.sub Nat.eqb]. rewrite (@CBN.sub_closed _ _ _ sc). reflexivity.
Qed.

Lemma forget_scope t : Arrows.scoped 0 t -> Arrows.scoped 0 (forget t).
Proof. intro sc. exact (proj2 (scoped_label _ _ _) sc). Qed.

Lemma choose_type F U T : VEnvWF F -> typed_at F U (signature T) (choose T).
Proof.
  intro wf. apply (@BottomProgram.sound F wf U []).
  repeat apply introT. apply Arrows.lookup. reflexivity.
Qed.

Lemma invokes F U T d q a b : typed_at F U (signature T) d ->
  typed_at F U T q -> typed_at F U T a -> typed_at F U T b ->
  typed_at F U T (ask d q a b).
Proof.
  unfold typed_at,signature. intros fn arg left right.
  rewrite fork in fn. pose proof (VHasType_app fn arg) as h.
  rewrite fixed,fork in h. pose proof (VHasType_app h left) as z.
  rewrite fixed,fork in z. pose proof (VHasType_app z right) as r.
  rewrite fixed in r. exact r.
Qed.

Section Test.
Context {F:VEnv} {high:bool} (h:Cases.regime F high) (U:nat)
  (env:environment) (ps:list name) (T:tree).
Let wf:=proj1 h.

Theorem impossible d : high=true -> Arrows.scoped 0 d -> ~answers F U env ps T d.
Proof.
  intros pos hd dec.
  set (p:=fun t:tm unit=>label (fun _=>T) t).
  assert (type:forall t,Arrows.scoped 0 t -> typed_at F U T (p t)).
  { intros t sc. exact (@Cases.all F high h U [] (p t) T pos
      (proj2 (scoped_label _ _ _) sc)). }
  set (q:=diagonal (forget d)).
  assert (sq:Arrows.scoped 0 q) by exact (closed (forget_scope hd)).
  pose proof (type q sq) as tq.
  pose proof (type omega ltac:(cbn;lia)) as ta.
  pose proof (type identity ltac:(cbn;lia)) as tb.
  pose proof (dec _ _ _ tq ta tb) as test.
  pose proof (@Fixed.scope F U [] (p q) wf (ex_intro _ (A T) tq)) as cq.
  pose proof (@Fixed.scope F U [] (p omega) wf (ex_intro _ (A T) ta)) as ca.
  pose proof (@Fixed.scope F U [] (p identity) wf (ex_intro _ (A T) tb)) as cb.
  pose proof (conj (conj (conj hd cq) ca) cb) as app.
  rewrite (obs env ps cq),(obs env ps ca),(obs env ps cb),
    (@obs env ps (ask d (p q) (p omega) (p identity)) app) in test.
  change (forget (ask d (p q) (p omega) (p identity))) with
    (Scott.test (forget d) (forget (p q)) (forget (p omega)) (forget (p identity))) in test.
  unfold p,forget in test. rewrite !roundtrip in test.
  destruct test as [yes no].
  pose proof (unfold_trap (forget_scope hd)) as loop.
  assert (reject:~wh_halts q).
  { intro halts. exact (Scott.omega_never (proj1 (yes halts) (proj1 loop halts))). }
  exact (reject (proj2 loop (proj2 (no reject) Scott.identity_halts))).
Qed.

Theorem possible : high=false -> answers F U env ps T (choose T).
Proof.
  intros lo q a b tq ta tb.
  assert (s:forall t,typed_at F U T t -> ok env ps t).
  { intros t ty. exact (@Machine.total F high h U env ps empty_context [] t lo
      ltac:(intros i bad;inversion bad) (ex_intro _ (A T) ty)). }
  pose proof (s q tq). pose proof (s a ta).
  pose proof (s _ (invokes (choose_type U T wf) tq ta tb)). tauto.
Qed.

Theorem boundary :
  (exists d,typed_at F U (signature T) d /\ answers F U env ps T d) <->
    ~at_number F 1.
Proof.
  rewrite <-(Cases.selector h). split.
  - intros (d&ty&dec) high_yes. exact (@impossible d high_yes
      (@Fixed.scope F U [] d wf (ex_intro _ (A (signature T)) ty)) dec).
  - intro no. exists (choose T). split;[apply choose_type,wf|apply possible].
    now destruct high.
Qed.
End Test.

Print Assumptions obs.
Print Assumptions closed.
Print Assumptions unfold_trap.
Print Assumptions forget_scope.
Print Assumptions choose_type.
Print Assumptions invokes.
Print Assumptions impossible.
Print Assumptions possible.
Print Assumptions boundary.
