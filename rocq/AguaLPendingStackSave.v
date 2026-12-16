(** The only callers of the extending workers first save the shared
    stack top. Once the nested worker returns, the original top is
    restored. Entries above the saved top remain unconstrained. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLPendingPinReadLevel AguaLPendingWorkerGraphCode
  AguaLPendingStackWriters AguaLPendingStackSafe AguaLPendingStackPush
  AguaLPendingStackGrow AguaLFrontIdGet AguaCheckerSourcePart023 AguaCheckerSourcePart024 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLPendingWorkerGraphCode AguaLPendingStackWriters AguaLPendingStackSafe
  AguaLPendingStackPush AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingStackSave.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add set64 exec invoke ld64 ldc.

Module G := AguaLPendingStackGrow.
Definition inc x := Binary BAdd (Var x) (Const (W 1)).
Definition block a b v w x f :=
  Seq (Assign a (Ld64 1 (Const (W 136))))
  (Seq (Assign b (Ld64 1 (Const (W 137))))
  (Seq (Ite (Compare Ule (Len64 144) (Var a)) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ule (Len64 145) (Var b)) (Stop (Const (W 0))) Skip)
  (Seq (St64 144 (Var a) (Var v))
  (Seq (St64 145 (Var b) (Var w))
  (Seq (St64 1 (Const (W 136)) (inc a))
  (Seq (St64 1 (Const (W 137)) (inc b))
  (Seq (Call [x] f [Var 0;Var 1;Var 2;Const (W 16777216);Var 4;Const (W 1);Var a;Var b])
  (Seq (St64 1 (Const (W 136)) (Var a))
  (Seq (St64 1 (Const (W 137)) (Var b)) (Return [Var x]))))))))))).

Lemma arguments s a b values :
  evalArgs [Var 0;Var 1;Var 2;Const (W 16777216);Var 4;Const (W 1);Var a;Var b] s = Ok values ->
  add (localsInit values 7) (localsInit values 5) = add (locals s b) (W 1).
Proof.
  cbn [evalArgs evalE bind]. intro Eval. injection Eval as Eq. subst values. reflexivity.
Qed.
Lemma restore k a b x f s r t :
  G.Work k -> String.eqb f "infer_lams" || String.eqb f "infer_pis" = true ->
  Nat.eqb b x = false -> top (heap s) = add (locals s b) (W 1) ->
  step P (exec P k)
    (Seq (Call [x] f [Var 0;Var 1;Var 2;Const (W 16777216);Var 4;Const (W 1);Var a;Var b])
    (Seq (St64 1 (Const (W 136)) (Var a))
    (Seq (St64 1 (Const (W 137)) (Var b)) (Return [Var x])))) s = Ok (r,t) ->
  top (heap t) = locals s b /\ Prefix (heap s) (heap t).
Proof.
  intros Below Name Apart Start Run.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run) as (u & First & Rest).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ First)
    as (values & vs & mid & Args & Call & Last).
  pose proof (Below _ _ _ _ _ Name Call
    (eq_trans (arguments _ _ _ _ Args) (eq_sym Start))) as Keep.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Back.
  assert (Base : locals u b = locals s b).
  { rewrite Last. change ((if Nat.eqb b x then hd (W 0) vs else locals mid b) = locals s b).
    rewrite Apart,Back. reflexivity. }
  destruct (take_store _ _ _ _ _ _ _ _ (W 136) (locals u a) Rest eq_refl eq_refl) as [_ G1].
  destruct (take_store _ _ _ _ _ _ _ _ (W 137) (locals u b) G1 eq_refl eq_refl) as [Inside G2].
  pose proof (take_return _ _ _ _ _ G2) as End. subst t. split.
  - exact (eq_trans (published (heap u) (locals u a) (locals u b) Inside) Base).
  - intros i Small.
    change (readWord (publish (heap u) (locals u a) (locals u b)) (tier0 145) i =
      readWord (heap s) (tier0 145) i).
    rewrite same,Last,setLocs_heap. exact (Keep _ Small).
Qed.

Lemma scope k a b v w x f s r t :
  G.Work k -> String.eqb f "infer_lams" || String.eqb f "infer_pis" = true ->
  Nat.eqb b x = false ->
  step P (exec P k) (block a b v w x f) s = Ok (r,t) ->
  Frame (heap s) (heap t).
Proof.
  intros Below Name Apart Run. unfold block,inc in Run.
  destruct (take_assign _ _ _ _ _ _ _ Run) as (lo & _ & G1).
  destruct (take_assign _ _ _ _ _ _ _ G1) as (hi & Read & G2).
  change (ld64 (heap s) (tier0 1) (W 137) = Ok hi) in Read.
  pose proof (front_id_ld64 _ _ _ _ Read) as Start.
  set (u := setLoc (setLoc s a lo) b hi) in *.
  assert (Base : locals u b = top (heap s)).
  { unfold u. cbn [setLoc locals]. rewrite Nat.eqb_refl. exact (eq_sym Start). }
  destruct (take_guard _ _ _ _ _ _ _ G2) as [_ G3].
  destruct (take_guard _ _ _ _ _ _ _ G3) as [Test G4].
  change (Ok (U (len64 (heap u) (tier0 145)) <=? U (locals u b)) = Ok false) in Test.
  injection Test as Small. pose proof (room _ _ Small) as Large.
  destruct (take_store _ _ _ _ _ _ _ _ (locals u a) (locals u v) G4 eq_refl eq_refl) as [_ G5].
  destruct (take_store _ _ _ _ _ _ _ _ (locals u b) (locals u w) G5 eq_refl eq_refl) as [_ G6].
  destruct (take_store _ _ _ _ _ _ _ _ (W 136) (add (locals u a) (W 1)) G6 eq_refl eq_refl) as [_ G7].
  destruct (take_store _ _ _ _ _ _ _ _ (W 137) (add (locals u b) (W 1)) G7 eq_refl eq_refl) as [Inside G8].
  set (m := set64 (heap u) (tier0 144) (locals u a) (locals u v)).
  pose proof (first (heap u) (locals u a) (locals u v)) as Before.
  change (Frame (heap s) m) in Before.
  assert (At : locals u b = top m) by (rewrite (proj1 Before);exact Base).
  change (fits (slot m (locals u b) (locals u w)) (add (locals u a) (W 1))) in Inside.
  pose proof (pushed _ _ _ _ _ At eq_refl Large Inside) as More.
  destruct (restore k a b x f
    (State (publish (slot m (locals u b) (locals u w))
      (add (locals u a) (W 1)) (add (locals u b) (W 1))) (locals u))
    r t Below Name Apart
    (published _ _ (add (locals u b) (W 1)) Inside) G8) as [End Keep].
  split;[exact (eq_trans End Base)|].
  exact (prior _ _ _ (static _ _ Before) (prior _ _ _ More Keep)).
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


Lemma outer_forall k s r t : Calls k -> G.Work k ->
  step P (exec P k) (body AguaCheckerSourceFn0760) s = Ok (r,t) -> Frame (heap s) (heap t).
Proof.
  intros Below Worker Run. cbn [body AguaCheckerSourceFn0760] in Run.
  guard_arg Run. call_arg Run Below a Infer. call_arg Run Below b Whnf.
  guard_arg Run. load_arg Run. load_arg Run. guard_arg Run. guard_arg Run.
  load_arg Run. call_arg Run Below c Fvar.
  pose proof (chain (heap s) a c Infer (chain a b c Whnf Fvar)) as Before.
  refine (chain (heap s) c (heap t) Before _).
  exact (scope k 11 12 10 9 13 "infer_pis" _ _ _ Worker eq_refl eq_refl Run).
Qed.
Lemma outer_lam k s r t : Calls k -> G.Work k ->
  step P (exec P k) (body AguaCheckerSourceFn0763) s = Ok (r,t) -> Frame (heap s) (heap t).
Proof.
  intros Below Worker Run. cbn [body AguaCheckerSourceFn0763] in Run.
  guard_arg Run. call_arg Run Below a Infer. call_arg Run Below b Whnf.
  guard_arg Run. call_arg Run Below c Fvar.
  pose proof (chain (heap s) a c Infer (chain a b c Whnf Fvar)) as Before.
  refine (chain (heap s) c (heap t) Before _).
  exact (scope k 8 9 7 3 10 "infer_lams" _ _ _ Worker eq_refl eq_refl Run).
Qed.
Lemma save k f vs s replies t :
  Calls k -> G.Work k -> f = "infer_forall" \/ f = "infer_lam" ->
  invoke P (exec P (Datatypes.S k)) f vs s = Ok (replies,t) ->
  Frame (heap s) (heap t).
Proof.
  intros Below Worker [Name|Name] Run;subst f.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ forall_code Run)
      as (r & u & Step & _ & Final). subst t. rewrite exec_unroll in Step.
    exact (outer_forall k _ _ _ Below Worker Step).
  - destruct (@invoke_body _ _ _ _ _ _ _ _ lam_code Run)
      as (r & u & Step & _ & Final). subst t. rewrite exec_unroll in Step.
    exact (outer_lam k _ _ _ Below Worker Step).
Qed.
End AguaLPendingStackSave.
Print Assumptions AguaLPendingStackSave.save.
