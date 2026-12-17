(** Child handles after a successful lv_node. Of the persistent level
    columns only the full-word successor payload requires a width bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLFrontIdGet AguaLArrayMemory AguaLPendingExprRows
  AguaLPendingParamRead AguaLPendingTempHandles AguaCheckerTemporaryLevelNode
  AguaCheckerSourcePart030 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLFrontIdGet AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempReads.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module T := AguaLPendingParamRead.
Module A := AguaLArrayMemory.
Definition Succ m := forall u i x,
  U u < 2 -> (u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0) ->
  U i < U (readWord m (tier0 1) (add (W 6) u)) ->
  ld64 m (tierA 6 u) i = Ok x -> Low x.
Definition Children m vs := hd (W 0) vs <> W 4 ->
  Handle m (hd (W 0) (tl vs)) /\ Handle m (hd (W 0) (tl (tl vs))).
Definition outside := Compare Ule
  (Ld64 1 (Binary BAdd (Const (W 6)) (Var 3))) (Var 4).
Local Opaque AguaCheckerSourceProgram W U add ld64 ldc run exec invoke X64Words.eqb.
Lemma child m h i x :
  Succ m ->
  evalC (E.Closed 0) (State m (localsInit [E.Tier h])) = Ok false ->
  evalC outside (State m (localsInit [W 0;W 0;W 0;E.Tier h;i])) = Ok false ->
  ld64 m (tierA 6 (E.Tier h)) i = Ok x -> Low x.
Proof.
  intros Width Open Count Read. apply (Width _ i x (E.small h) (E.active _ _ Open));[|exact Read].
  cbn [outside evalC evalCmp evalE evalBin bind locals localsInit nth heap] in Count.
  destruct (ld64 m (tier0 1) (add (W 6) (E.Tier h))) as [n|err] eqn:Size;
    cbn [bind] in Count;[|discriminate].
  injection Count as Bound. rewrite (front_id_ld64 _ _ _ _ Size).
  exact (proj1 (Z.leb_gt _ _) Bound).
Qed.
Lemma unary k s r t :
  step P (exec P k) (Return [Const (W 1);Ld64T 6 (Var 3) (Var 4);Const (W 0)]) s = Ok (r,t) ->
  (forall x, ld64 (heap s) (tierA 6 (locals s 3)) (locals s 4) = Ok x -> Low x) ->
  Children (heap s) (retVal r).
Proof.
  cbn [step evalArgs evalE bind].
  destruct (ld64 (heap s) (tierA 6 (locals s 3)) (locals s 4)) as [x|err];
    cbn [bind];[|discriminate].
  intros Run Width. injection Run as Flag Last. subst r. intros _.
  split;apply Small;[exact (Width x eq_refl)|exact zero].
Qed.
Lemma halves x : Low (half32b false x) /\ Low (half32b true x).
Proof.
  unfold Low. split.
  - rewrite A.half32b_low,A.low_half_unsigned. exact (proj2 (A.lower_half_range x)).
  - rewrite A.half32b_high,A.high_half_unsigned. exact (proj2 (A.upper_half_range x)).
Qed.
Lemma binary k a g s r t :
  step P (exec P k)
    (Return [Const (W g);Ld32H a (Var 3) (Var 4) false;Ld32H a (Var 3) (Var 4) true])
    s = Ok (r,t) -> Children (heap s) (retVal r).
Proof.
  cbn [step evalArgs evalE bind].
  destruct (ld64 (heap s) (tierA a (locals s 3)) (locals s 4)) as [x|err];
    cbn [bind];[|discriminate].
  intro Run. injection Run as Flag Last. subst r. intros _.
  split;apply Small;[exact (proj1 (halves x))|exact (proj2 (halves x))].
Qed.
Lemma param k es s r t :
  step P (exec P k) (Return (Const (W 4)::es)) s = Ok (r,t) ->
  Children (heap s) (retVal r).
Proof.
  cbn [step evalArgs evalE bind].
  destruct (evalArgs es s);[|discriminate].
  intro Run. injection Run as Flag Last. subst r. intro Not. exact (False_rect _ (Not eq_refl)).
Qed.
Theorem read k s h vs t :
  Handle (heap s) h -> Succ (heap s) ->
  invoke P (exec P k) "lv_node" [h] s = Ok (vs,t) -> Children (heap s) vs.
Proof.
  intros Tree Width Call. destruct Tree as [h Narrow|h tag a b Row Diff A' B'].
  2:{ destruct (checker_temporary_level_node k s h tag a b vs t Row Call) as [_ Eq].
      subst vs. intros _. exact (conj A' B'). }
  destruct (@invoke_body _ _ _ _ _ _ _ _ T.code Call) as (r & last & Body & Values & End).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0987] in Body.
  destruct (E.choose _ _ _ _ _ _ _ Body eq_refl) as [[Test Raw]|[_ Nodes]].
  { change (evalC T.high (State (heap s) (localsInit [h])) = Ok true) in Test.
    rewrite (low_branch (heap s) h Narrow) in Test. discriminate Test. }
  destruct (E.assign _ _ _ _ _ _ _ Nodes) as (kind & _ & A0).
  destruct (E.assign _ _ _ _ _ _ _ A0) as (u & Tier & B).
  change (Ok (E.Tier h) = Ok u) in Tier. injection Tier as Eq. subst u.
  destruct (E.assign _ _ _ _ _ _ _ B) as (i & _ & C).
  destruct (E.guard _ _ _ _ _ _ C) as [Open D].
  destruct (E.choose _ _ _ _ _ _ _ D eq_refl) as [[_ Z0]|[_ Rest1]].
  { pose proof (proj2 (E.guard _ _ _ _ _ _ Z0)) as Run.
    cbn [step evalArgs evalE bind] in Run. injection Run as Flag Last. subst r.
    intros _. split;apply Small;exact zero. }
  destruct (E.choose _ _ _ _ _ _ _ Rest1 eq_refl) as [[_ One]|[_ Rest2]].
  { destruct (E.guard _ _ _ _ _ _ One) as [Count Run].
    exact (unary _ _ _ _ Run (fun x => child (heap s) h i x Width Open Count)). }
  destruct (E.choose _ _ _ _ _ _ _ Rest2 eq_refl) as [[_ Two]|[_ Rest3]].
  { exact (binary _ _ _ _ _ _ (proj2 (E.guard _ _ _ _ _ _ Two))). }
  destruct (E.choose _ _ _ _ _ _ _ Rest3 eq_refl) as [[_ Three]|[_ Rest4]].
  { exact (binary _ _ _ _ _ _ (proj2 (E.guard _ _ _ _ _ _ Three))). }
  destruct (E.choose _ _ _ _ _ _ _ Rest4 eq_refl) as [[_ Four]|[_ Failed]].
  - exact (param _ _ _ _ _ (proj2 (E.guard _ _ _ _ _ _ Four))).
  - discriminate Failed.
Qed.
End AguaLPendingTempReads.
Print Assumptions AguaLPendingTempReads.read.
