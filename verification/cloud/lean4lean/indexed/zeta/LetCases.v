(** A pair of public definitions whose let binds the function parameter.
    One ignores the new binding and returns the parameter directly.
    The other uses the new binding twice under an abstraction. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require Reduction Scott BottomRawInfer PolicyCore PolicyTrace PolicyImage.
From Front Require Import HeadScan HeadStep HeadDecide.
From Front Require HeadExact.
From Bridge Require Observe CostTable Bare.
From Live Require Import Twins.
From Live Require Probe Suspend.
From Peel Require Strip Refine PathCases.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition lets x y:=ELet NameAnon (paint b) x y false.
Definition ignored:=lam (lets (EBVar 0) (EBVar 1)).
Definition twice:=ELam NameAnon BDefault (paint a)
  (EApp (EBVar 1) (EApp (EBVar 1) (EBVar 0))).
Definition duplicated:=lam (lets (EBVar 0) twice).
Definition identity:=body (ident a).
Definition run v f:=whnf f (env v) [] empty_context (call c identity).

Example admitted :
  accepted ignored /\ accepted duplicated /\
  defeq 12 [] [] empty_context ignored duplicated=Accept true /\
  check_defeq 12 [] [] empty_context ignored duplicated=Accept tt.
Proof. vm_compute. repeat split. Qed.

Example visible :
  map (run ignored) (seq 0 3)=repeat (Decline OutOfFuel) 3 /\
  map (run duplicated) (seq 0 3)=repeat (Decline OutOfFuel) 3 /\
  run ignored 3=Accept identity /\
  run duplicated 3=Accept (instantiate twice identity) /\
  run ignored 3<>run duplicated 3.
Proof. vm_compute. repeat split. discriminate. Qed.

Example opaque :
  Strip.erase (env ignored)=env ignored /\ Strip.erase (env duplicated)=env duplicated /\
  CostTable.table (env ignored)=CostTable.table (env duplicated) /\
  Refine.run (env ignored) [c]=None /\ Refine.run (env duplicated) [c]=None.
Proof. vm_compute. repeat split. Qed.

Lemma cancel x d y : Syntax.subst d y (Syntax.lift 1 d x)=x.
Proof.
  induction x in d|-*;cbn [Syntax.lift Syntax.subst];try reflexivity;
    try solve [f_equal;auto].
  destruct (Nat.leb_spec d n).
  - change (1+n) with (S n).
    rewrite (proj2 (Nat.eqb_neq (S n) d) ltac:(lia)),(proj2 (Nat.ltb_lt d (S n)) ltac:(lia)).
    reflexivity.
  - rewrite (proj2 (Nat.eqb_neq n d) ltac:(lia)),(proj2 (Nat.ltb_ge d n) ltac:(lia)).
    reflexivity.
Qed.

Definition steps mode v g ps f m :=
  run_whnf_rounds m (step mode (env v) ps g f).

Lemma enters mode v ps g f x :
  step mode (env v) ps g (S f) (call c x)=Accept (WhnfContinue (EApp Twins.link x)).
Proof.
  change (call c x) with (start false (call c x)).
  rewrite (@Bare.initial mode (env v) ps g c c ty HintOpaque (Some Twins.link)
    eq_refl (S f) false x). now destruct x.
Qed.

Lemma opening mode v g ps f m x :
  steps mode v g ps (S (S f)) (S (S m)) (call c x)=
  steps mode v g ps (S (S f)) m (EApp v x).
Proof.
  unfold steps. cbn [run_whnf_rounds]. rewrite enters.
  cbn [Syntax.bind run_whnf_rounds].
  change Twins.link with (ELam NameAnon BDefault (paint b) (wrap [z] (EBVar 0))).
  rewrite (@HeadStep.after mode (env v) ps g (S (S f)) _ _ _ [z] x).
  change (wrap [z] x) with (call z x).
  rewrite (@Bare.initial mode (env v) ps g z z ty HintOpaque (Some v)
    eq_refl (S (S f)) true x). now destruct x.
Qed.

(** After entering c and z, beta and zeta share one round. Returning
    to the outer parameter undoes the lift under the unused let. *)
Lemma release mode g ps f m x : program g x ->
  steps mode ignored g ps (S (S f)) (S m) (EApp ignored x)=
    core (S f) (env ignored) ps g x.
Proof.
  intro pg.
  assert (eq:whnf_core_step (checker_mode mode (S (S f)) (env ignored) ps)
    (S (S f)) (env ignored) ps false g (EApp ignored x)=core (S f) (env ignored) ps g x).
  { change (PolicyCore.local mode (S f) (env ignored) ps g
        (instantiate (Syntax.lift 1 0 x) x)=core (S f) (env ignored) ps g x).
    unfold instantiate. rewrite cancel. now apply PolicyCore.stable. }
  unfold steps.
  destruct (@core_sound (env ignored) ps g (S f) x pg) as [miss|(y & yes & _ & quiet)].
  - rewrite miss in eq |- *. apply run_whnf_rounds_decline.
    unfold step,whnf_round_step. now rewrite eq.
  - rewrite yes in eq |- *. pose proof (quiet_finish quiet eq) as ok.
    unfold step. cbn [run_whnf_rounds]. now rewrite ok.
Qed.

Lemma delay mode g ps f m x :
  steps mode duplicated g ps (S (S f)) (S m) (EApp duplicated x)=
    Accept (instantiate twice x).
Proof. reflexivity. Qed.

Lemma small mode v ps g x :
  whnf_method (checker_mode mode 2 (env v) ps) g (call c x)=Decline OutOfFuel.
Proof.
  change (steps mode v g ps 1 (whnf_round_limit mode) (call c x)=Decline OutOfFuel).
  unfold steps. destruct (whnf_round_limit mode) as [|m];[reflexivity|].
  cbn [run_whnf_rounds].
  rewrite enters. cbn [Syntax.bind]. destruct m;reflexivity.
Qed.

Lemma enough mode : exists m,whnf_round_limit mode=S (S (S m)).
Proof. exists (Nat.pred (Nat.pred (Nat.pred (whnf_round_limit mode)))). destruct mode;reflexivity. Qed.

Theorem strict_method mode ps g f x : program g x ->
  whnf_method (checker_mode mode f (env ignored) ps) g (call c x)=
    core (f-2) (env ignored) ps g x.
Proof.
  intro pg. destruct f as [|[|[|f]]];[reflexivity|destruct mode;reflexivity| |].
  - rewrite small. reflexivity.
  - replace (S (S (S f))-2) with (S f) by lia.
    change (steps mode ignored g ps (S (S f)) (whnf_round_limit mode) (call c x)=core (S f) (env ignored) ps g x).
    destruct (enough mode) as [m len]. rewrite len,opening.
    now apply release.
Qed.

Theorem lazy_method mode ps g f x :
  whnf_method (checker_mode mode f (env duplicated) ps) g (call c x)=
    if 3<=?f then Accept (instantiate twice x) else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|f]]];[reflexivity|destruct mode;reflexivity| |].
  - now apply small.
  - change (steps mode duplicated g ps (S (S f)) (whnf_round_limit mode) (call c x)=Accept (instantiate twice x)).
    destruct (enough mode) as [m len]. rewrite len,opening.
    apply delay.
Qed.

Lemma local_program colour t : (forall t,forget (colour t)=t) -> Arrows.scoped 0 t ->
  program empty_context (body (colour t)).
Proof.
  intros erase sc. exists 0,BottomWorld.bottom,(colour t). split;[intros i lt;lia|].
  split;[|reflexivity]. apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
  change (Arrows.scoped 0 (forget (colour t))). now rewrite erase.
Qed.

Theorem reflects colour : (forall t,forget (colour t)=t) ->
  Observe.reflects (env ignored) [c] colour.
Proof.
  intros erase t sc. pose proof (@local_program colour t erase sc) as pg.
  pose proof (@PolicyTrace.reaches BottomWorld.bottom (colour t)) as reach.
  rewrite erase in reach. rewrite <-reach. unfold Observe.succeeds,whnf,checker.
  split.
  - intros ([|f] & y & hit);[discriminate|].
    rewrite HeadExact.supported,BottomRawInfer.support in hit.
    change (wrap [c] (body (colour t))) with (call c (body (colour t))) in hit.
    rewrite strict_method in hit by exact pg. exists y. exact (PolicyImage.sound pg hit).
  - intros (y & img). destruct (@PolicyImage.complete (env ignored) [] empty_context _ _ pg img)
      as (f & _ & hit). exists (S (S f)),y. rewrite HeadExact.supported,BottomRawInfer.support.
    change (wrap [c] (body (colour t))) with (call c (body (colour t))).
    rewrite strict_method by exact pg. now replace (S (S f)-2) with f by lia.
Qed.

Theorem always colour : (forall t,forget (colour t)=t) ->
  forall t,Arrows.scoped 0 t -> Observe.succeeds (env duplicated) [c] colour t.
Proof.
  intros _ t _. exists 3,(instantiate twice (body (colour t))). unfold whnf,checker.
  rewrite HeadExact.supported,BottomRawInfer.support.
  change (wrap [c] (body (colour t))) with (call c (body (colour t))).
  rewrite lazy_method. reflexivity.
Qed.

Corollary fails colour : (forall t,forget (colour t)=t) ->
  ~Observe.reflects (env duplicated) [c] colour.
Proof.
  intros erase obs. apply Scott.omega_never.
  apply (proj1 (obs Reduction.omega ltac:(cbn;lia))). apply always;[exact erase|cbn;lia].
Qed.

(** A checked definition named like the native Boolean callback is
    harmless if discarded. Zeta does not force the initializer.
    Public support and typing still visit unused initializers. *)
Definition alarm:=call PathCases.hook PathCases.x.
Definition discard y:=ELet NameAnon CostTable.Test.B y PathCases.x false.
Definition use:=ELet NameAnon CostTable.Test.B alarm (EBVar 0) false.
Definition evaluate f:=whnf f PathCases.graph' [] empty_context.
Definition test:=fun x=>check 14 PathCases.graph' [] empty_context x CostTable.Test.B.
Example native :
  check_declarations 14 [] PathCases.requests=Accept PathCases.graph' /\
  test (discard alarm)=Accept tt /\ test use=Accept tt /\
  evaluate 2 alarm=Decline UnsupportedExpression /\
  evaluate 1 (discard alarm)=Decline OutOfFuel /\
  evaluate 2 (discard alarm)=Accept PathCases.x /\
  evaluate 2 use=Decline OutOfFuel /\ evaluate 3 use=Decline UnsupportedExpression.
Proof. split;[exact (proj1 PathCases.public)|]. vm_compute. repeat split. Qed.

Example checked_unused :
  test (discard (ESort LZero))=Reject TypeMismatch /\
  evaluate 2 (discard (ESort LZero))=Accept PathCases.x /\
  evaluate 2 (discard (ELit (LitNat 0)))=Decline UnsupportedExpression /\
  whnf_method (checker 2 PathCases.graph' []) empty_context
    (discard (ELit (LitNat 0)))=Accept PathCases.x.
Proof. vm_compute. repeat split. Qed.

Lemma instructions n :
  read (env ignored) n=read (env duplicated) n /\
  Suspend.peek (env ignored) n=Suspend.peek (env duplicated) n.
Proof.
  unfold read,Suspend.peek,env. cbn [find_decl entry exposed decl_name].
  destruct (name_eqb n c),(name_eqb n z);split;reflexivity.
Qed.

Theorem all_words w : Refine.run (env ignored) w=Refine.run (env duplicated) w.
Proof.
  destruct opaque as (left & right & plan & _).
  unfold Refine.run,Probe.run. rewrite left,right,plan.
  destruct (CostTable.plan _ _) as [d [|n t]];[reflexivity|].
  unfold Probe.inspect,Observe.inspect,Probe.extra.
  now rewrite (proj1 (instructions n)),(proj2 (instructions n)).
Qed.

(** Executable equality and the complete set of old probe answers
    still allow opposite observations after raw replacement. *)
Theorem counterexample colour : (forall t,forget (colour t)=t) ->
  exists v u,accepted v /\ accepted u /\
    check_defeq 12 [] [] empty_context v u=Accept tt /\
    (forall w,Refine.run (env v) w=Refine.run (env u) w) /\
    Observe.reflects (env v) [c] colour /\ ~Observe.reflects (env u) [c] colour.
Proof.
  intro erase. destruct admitted as (ad & ad' & _ & eq). exists ignored,duplicated.
  split;[exact ad|]. split;[exact ad'|]. split;[assumption|]. split;[exact all_words|].
  split;[now apply reflects|now apply fails].
Qed.

Definition add y := InputDefinition HintOpaque (CostTable.Test.key 76) [] CostTable.Test.B y InputSafe.
Definition added y := row (CostTable.Test.key 76) CostTable.Test.B HintOpaque (Some y).
Example native_batch :
  check_declarations 14 PathCases.graph' [add (discard alarm)]=
    Accept (added (discard alarm)::PathCases.graph') /\
  check_declarations 14 PathCases.graph' [add use]=Accept (added use::PathCases.graph') /\
  check_declarations 14 PathCases.graph' [add (discard (ESort LZero))]=Reject TypeMismatch.
Proof. vm_compute. repeat split. Qed.

(** These method equations quantify over both policies. Only the
    public preflight can see unsupported syntax in a discarded value. *)
Lemma discard_method mode f y :
  whnf_method (checker_mode mode f PathCases.graph' []) empty_context (discard y)=
    if 2<=?f then Accept PathCases.x else Decline OutOfFuel.
Proof. destruct f as [|[|f]],mode;reflexivity. Qed.

Lemma use_method mode f :
  whnf_method (checker_mode mode f PathCases.graph' []) empty_context use=
    if 3<=?f then Decline UnsupportedExpression else Decline OutOfFuel.
Proof. destruct f as [|[|[|f]]],mode;reflexivity. Qed.

Theorem discard_public f y :
  evaluate (S f) (discard y)=
    if core_supported PathCases.graph' y then
      if 1<=?f then Accept PathCases.x else Decline OutOfFuel
    else Decline UnsupportedExpression.
Proof.
  unfold evaluate,whnf,checker. rewrite discard_method.
  change (core_supported PathCases.graph' (discard y)) with
    (true && core_supported PathCases.graph' y && true).
  now rewrite andb_true_l,andb_true_r.
Qed.

Definition lookup_body y f:=whnf f (added y::PathCases.graph') [] empty_context
  (EConst (CostTable.Test.key 76) []).
Example named :
  check_declarations 14 [] (PathCases.requests++[add (discard alarm)])=
    Accept (added (discard alarm)::PathCases.graph') /\
  check_declarations 14 [] (PathCases.requests++[add use])=Accept (added use::PathCases.graph') /\
  lookup_body (discard alarm) 2=Accept PathCases.x /\
  lookup_body use 2=Decline OutOfFuel /\ lookup_body use 3=Decline UnsupportedExpression.
Proof. vm_compute. repeat split. Qed.

Print Assumptions admitted.
Print Assumptions visible.
Print Assumptions opaque.
Print Assumptions cancel.
Print Assumptions enters.
Print Assumptions opening.
Print Assumptions release.
Print Assumptions delay.
Print Assumptions small.
Print Assumptions enough.
Print Assumptions strict_method.
Print Assumptions lazy_method.
Print Assumptions local_program.
Print Assumptions reflects.
Print Assumptions always.
Print Assumptions fails.
Print Assumptions native.
Print Assumptions checked_unused.
Print Assumptions instructions.
Print Assumptions all_words.
Print Assumptions counterexample.
Print Assumptions native_batch.
Print Assumptions discard_method.
Print Assumptions use_method.
Print Assumptions discard_public.
Print Assumptions named.
