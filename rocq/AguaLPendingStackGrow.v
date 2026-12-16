(** Both workers append to the same stack, with different payloads.
    Each iteration has a live top equal to base + count. No arithmetic
    assumptions on the caller's base or initial count are needed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLPendingPinReadLevel AguaLPendingWorkerGraphCode
  AguaLPendingStackWriters AguaLPendingStackSafe AguaLPendingStackPush
  AguaCheckerSourcePart023 AguaCheckerSourcePart024 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLPendingWorkerGraphCode AguaLPendingStackWriters AguaLPendingStackSafe
  AguaLPendingStackPush.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingStackGrow.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add set64 exec invoke ld64 ldc.

Definition Work k := forall f vs s replies t,
  String.eqb f "infer_lams" || String.eqb f "infer_pis" = true ->
  invoke P (exec P k) f vs s = Ok (replies,t) ->
  add (localsInit vs 7) (localsInit vs 5) = top (heap s) ->
  Prefix (heap s) (heap t).
Definition Ready s := add (locals s 7) (locals s 5) = top (heap s).
Definition Correct c := forall k s r t, Calls k -> Ready s ->
  step P (exec P k) c s = Ok (r,t) ->
  r = Normal /\ Ready t /\ Grows (heap s) (heap t).

Definition off a := Binary BAdd (Var a) (Var 5).
Definition append a b :=
  Seq (Ite (Compare Ule (Len64 144) (off 6)) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ule (Len64 145) (off 7)) (Stop (Const (W 0))) Skip)
  (Seq (St64 144 (off 6) (Var a))
  (Seq (St64 145 (off 7) (Var b))
  (Seq (Assign 5 (Binary BAdd (Var 5) (Const (W 1))))
  (Seq (St64 1 (Const (W 136)) (off 6))
  (Seq (St64 1 (Const (W 137)) (off 7))
  (Seq (Assign 3 (Binary BSub (Var 3) (Const (W 1)))) (Assign 4 (Var 11))))))))).
Lemma appends a b : Correct (append a b).
Proof.
  intros k s r t _ Start Run. unfold append,off in Run.
  destruct (take_guard _ _ _ _ _ _ _ Run) as [_ G1].
  destruct (take_guard _ _ _ _ _ _ _ G1) as [Test G2].
  change (Ok (U (len64 (heap s) (tier0 145)) <=? U (add (locals s 7) (locals s 5))) = Ok false) in Test.
  injection Test as Small.
  pose proof (room _ _ Small) as Large.
  destruct (take_store _ _ _ _ _ _ _ _ (add (locals s 6) (locals s 5)) (locals s a) G2 eq_refl eq_refl)
    as [_ G3].
  destruct (take_store _ _ _ _ _ _ _ _ (add (locals s 7) (locals s 5)) (locals s b) G3 eq_refl eq_refl)
    as [_ G4].
  destruct (take_assign _ _ _ _ _ _ _ G4) as (n & Inc & G5).
  change (Ok (add (locals s 5) (W 1)) = Ok n) in Inc. injection Inc as Eq. subst n.
  set (m := set64 (heap s) (tier0 144) (add (locals s 6) (locals s 5)) (locals s a)).
  set (j := add (locals s 7) (locals s 5)).
  set (x := add (locals s 6) (add (locals s 5) (W 1))).
  set (y := add (locals s 7) (add (locals s 5) (W 1))).
  destruct (take_store _ _ _ _ _ _ _ _ (W 136) x G5 eq_refl eq_refl) as [_ G6].
  destruct (take_store _ _ _ _ _ _ _ _ (W 137) y G6 eq_refl eq_refl) as [Inside G7].
  change (fits (slot m j (locals s b)) x) in Inside.
  destruct (take_assign _ _ _ _ _ _ _ G7) as (v & _ & G8).
  cbn [step evalE bind] in G8. injection G8 as Flag Last. subst r t.
  pose proof (first (heap s) (add (locals s 6) (locals s 5)) (locals s a)) as Before.
  change (Frame (heap s) m) in Before.
  assert (At : j = top m) by (rewrite (proj1 Before);exact Start).
  assert (Inc : y = add j (W 1)) by (unfold y,j;rewrite add_assoc;reflexivity).
  pose proof (pushed m j (locals s b) x y At Inc Large Inside) as More.
  split;[reflexivity|]. split.
  - exact (eq_sym (published _ _ y Inside)).
  - split.
    + change (U (top (heap s)) <= U (top (publish (slot m j (locals s b)) x y))).
      rewrite <- (proj1 Before). exact (proj1 More).
    + exact (prior _ _ _ (static _ _ Before) (proj2 More)).
Qed.
Definition part fd := match body fd with
  | Seq (While _ c) _ => c
  | _ => Skip
  end.
Lemma finish k s r t u a b :
  Calls k -> Ready s -> Frame (heap s) (heap u) ->
  locals u 7 = locals s 7 -> locals u 5 = locals s 5 ->
  step P (exec P k) (append a b) u = Ok (r,t) ->
  r = Normal /\ Ready t /\ Grows (heap s) (heap t).
Proof.
  intros Below Start Earlier Base Count Run.
  assert (At : Ready u) by (unfold Ready;rewrite Base, Count, (proj1 Earlier);exact Start).
  destruct (appends _ _ k u r t Below At Run) as (Flag & Next & More).
  split;[exact Flag|]. split;[exact Next|]. split.
  - rewrite <- (proj1 Earlier). exact (proj1 More).
  - exact (prior _ _ _ (static _ _ Earlier) (proj2 More)).
Qed.

Local Ltac load_arg h :=
  let next := fresh "After" in
  destruct (take_assign _ _ _ _ _ _ _ h) as (? & _ & next);clear h;rename next into h.
Local Ltac guard_arg h :=
  let next := fresh "After" in
  destruct (take_guard _ _ _ _ _ _ _ h) as [_ next];clear h;rename next into h.
Local Ltac call_arg h below m keep :=
  let next := fresh "After" in
  destruct (take_call _ _ _ _ _ _ _ _ below h eq_refl) as (? & m & keep & next);
  clear h;rename next into h.

Lemma lams : Correct (part AguaCheckerSourceFn0766).
Proof.
  intros k s r t Below Start Run. cbn [part body AguaCheckerSourceFn0766] in Run.
  load_arg Run. load_arg Run. guard_arg Run. guard_arg Run. load_arg Run. load_arg Run.
  call_arg Run Below a Inst. call_arg Run Below b Infer. call_arg Run Below c Whnf.
  guard_arg Run. call_arg Run Below d Fvar.
  refine (finish k s r t _ 15 12 Below Start _ _ _ Run);try reflexivity.
  exact (chain (heap s) a d Inst (chain a b d Infer (chain b c d Whnf Fvar))).
Qed.
Lemma pis : Correct (part AguaCheckerSourceFn0770).
Proof.
  intros k s r t Below Start Run. cbn [part body AguaCheckerSourceFn0770] in Run.
  load_arg Run. load_arg Run. guard_arg Run. guard_arg Run. load_arg Run. load_arg Run.
  call_arg Run Below a Inst. call_arg Run Below b Infer. call_arg Run Below c Whnf.
  guard_arg Run. load_arg Run. load_arg Run. guard_arg Run. guard_arg Run. load_arg Run.
  call_arg Run Below d Fvar.
  refine (finish k s r t _ 16 15 Below Start _ _ _ Run);try reflexivity.
  exact (chain (heap s) a d Inst (chain a b d Infer (chain b c d Whnf Fvar))).
Qed.

Lemma loop k test c tail s r t :
  Correct c -> (forall j, (j <= k)%nat -> Calls j) ->
  Ready s -> step P (exec P k) (Seq (While test c) tail) s = Ok (r,t) ->
  exists u, Grows (heap s) (heap u) /\ step P (exec P k) tail u = Ok (r,t).
Proof.
  intros Correct All Start Run.
  assert (Iter : forall j s r t, (j <= k)%nat -> Ready s ->
    step P (exec P j) (While test c) s = Ok (r,t) ->
    r = Normal /\ Grows (heap s) (heap t)).
  { intro j. induction j as [|j IH];intros u flag v Le At WhileRun;
      cbn [step] in WhileRun;destruct (bind_ok WhileRun) as [testval [_ Rest]];
      destruct testval.
    - destruct (bind_ok Rest) as [[sig mid] [Body Next]].
      destruct (Correct _ _ _ _ (All _ Le) At Body) as [Eq _]. subst sig.
      change (exec P 0 (While test c) mid = Ok (flag,v)) in Next.
      rewrite exec_zero in Next. discriminate.
    - injection Rest as Eq Last. subst flag v.
      exact (conj eq_refl (static _ _ (refl _))).
    - destruct (bind_ok Rest) as [[sig mid] [Body Next]].
      destruct (Correct _ _ _ _ (All _ Le) At Body) as (Eq & ReadyNext & More). subst sig.
      change (exec P (Datatypes.S j) (While test c) mid = Ok (flag,v)) in Next.
      rewrite exec_unroll in Next.
      destruct (IH mid flag v ltac:(lia) ReadyNext Next) as [End Later].
      split;[exact End|]. split.
      + exact (Z.le_trans _ _ _ (proj1 More) (proj1 Later)).
      + exact (prior _ _ _ More (proj2 Later)).
    - injection Rest as Eq Last. subst flag v.
      exact (conj eq_refl (static _ _ (refl _))). }
  cbn [step] in Run. destruct (bind_ok Run) as [[sig u] [Before Rest]].
  destruct (Iter k s sig u (Nat.le_refl _) Start Before) as [Eq More]. subst sig.
  exists u. exact (conj More Rest).
Qed.
Lemma worker k test c xs f es results s r t :
  Correct c -> ordinaryCall f || leaf f = true ->
  (forall j, (j <= k)%nat -> Calls j) ->
  Ready s ->
  step P (exec P k) (Seq (While test c) (Seq (Call xs f es) (Return results))) s = Ok (r,t) ->
  Prefix (heap s) (heap t).
Proof.
  intros Correct Select Below At Run.
  destruct (loop _ _ _ _ _ _ _ Correct Below At Run) as (u & More & Exit).
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Exit) as (v & RunCall & Last).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ RunCall)
    as (values & vs & mid & _ & Call & Back).
  pose proof (take_return _ _ _ _ _ Last) as End. subst t v. rewrite setLocs_heap.
  exact (prior _ _ _ More (proj2 (Below k (Nat.le_refl _) _ _ _ _ _ Select Call))).
Qed.
Lemma work k : (forall j, (j <= k)%nat -> Calls j) -> Work (Datatypes.S k).
Proof.
  intros Below f vs s replies t Select Run Start.
  apply orb_true_iff in Select as [Name|Name];apply String.eqb_eq in Name;subst f.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ lams_code Run)
      as (r & u & Step & _ & Final). subst t. rewrite exec_unroll in Step.
    cbn [body AguaCheckerSourceFn0766] in Step.
    refine (worker k _ _ _ _ _ _ _ r u _ _ Below _ Step);[exact lams|reflexivity|exact Start].
  - destruct (@invoke_body _ _ _ _ _ _ _ _ pis_code Run)
      as (r & u & Step & _ & Final). subst t. rewrite exec_unroll in Step.
    cbn [body AguaCheckerSourceFn0770] in Step.
    refine (worker k _ _ _ _ _ _ _ r u _ _ Below _ Step);[exact pis|reflexivity|exact Start].
Qed.
End AguaLPendingStackGrow.
Print Assumptions AguaLPendingStackGrow.work.
