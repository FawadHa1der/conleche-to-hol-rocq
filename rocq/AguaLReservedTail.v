(** After the second cursor, all four calls have the same remaining
    source depth. Preserve every error, the check on each return word,
    and the exact array writes of the inlined reserved-pins body. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCheckModeProgram
  AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLRomPairSource
  AguaCheckerInlinedProgram AguaLBceState AguaLBcePostContract AguaLBcePost.
Import ListNotations X64Words AguaL AguaLCheckModeProgram AguaLCheckLoadedIntern
  AguaLCheckLoadedNames AguaLRomPairSource AguaLBceState AguaLBcePostContract AguaLBcePost.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLReservedTail.

Definition guarded i name args tail :=
  Seq (Call [i] name args)
    (Seq (Ite (Compare Ule (Const (W 4294967296)) (Var i))
      (Stop (Const (W 0))) Skip) tail).
Definition writes :=
  Seq (St64 128 (Const (W 52)) (Var 1))
   (Seq (St64 128 (Const (W 53)) (Var 2))
    (Seq (St64 128 (Const (W 54)) (Var 4))
     (Seq (St64 128 (Const (W 0)) (Const (W 1))) (Return [Const (W 0)])))).

Lemma reserved_tail :
  afterSecond =
  guarded 1 "intern_ls" [Const (W 0); Const (W 0)]
   (guarded 2 "intern_zero" []
    (guarded 3 "intern_succ" [Var 2]
     (guarded 4 "intern_sort" [Var 3] writes))).
Proof. reflexivity. Qed.

Local Opaque AguaCheckerInlinedProgram afterSecond invoke exec.
Local Notation P := AguaCheckerInlinedProgram.
Local Notation answerType := (result (list word * mem)).

Definition listCall k m := run P k "intern_ls" [W 0; W 0] m.
Definition tooLarge v := evalCmp Ule (W 4294967296) v.
Definition accept (r : answerType) (next : word -> mem -> answerType) :=
  match r with
  | Error e => Error e
  | Ok (vs,m) =>
      let v := hd (W 0) vs in
      if tooLarge v then Error (Aborted (W 0)) else next v m
  end.

Definition store m i v (next : mem -> answerType) :=
  if bound i (words m (tier0 128)) then next (set64 m (tier0 128) i v)
  else Error OutOfBounds.
Definition publish m ls zero sort :=
  store m (W 52) ls (fun a =>
  store a (W 53) zero (fun b =>
  store b (W 54) sort (fun c =>
  store c (W 0) (W 1) (fun d => Ok ([W 0], d))))).
Definition afterList k ls m :=
  accept (run P k "intern_zero" [] m) (fun zero a =>
  accept (run P k "intern_succ" [zero] a) (fun succ b =>
  accept (run P k "intern_sort" [succ] b) (fun sort c =>
  publish c ls zero sort))).
Definition tailRun k m := accept (listCall k m) (afterList k).

Definition answer k code s := bodyResult (step P (exec P k) code s).
Lemma guarded_step k i name args tail s actual next :
  evalArgs args s = Ok actual ->
  (forall v m, answer k tail (setLoc (State m (locals s)) i v) = next v m) ->
  answer k (guarded i name args tail) s =
    accept (run P k name actual (heap s)) next.
Proof.
  intros Args Cont. unfold answer, guarded.
  rewrite (call_resume P k [i] name args _ s actual Args).
  destruct (run P k name actual (heap s)) as [[vs t]|e]; [|reflexivity].
  cbn [resume setLocs step evalC evalE bind setLoc locals accept].
  rewrite Nat.eqb_refl. unfold tooLarge.
  destruct (evalCmp Ule (W 4294967296) (hd (W 0) vs)); [reflexivity|].
  exact (Cont (hd (W 0) vs) t).
Qed.

Lemma store_step k i e tail s v next :
  evalE e s = Ok v ->
  (forall m, answer k tail (setHeap s m) = next m) ->
  answer k (Seq (St64 128 (Const i) e) tail) s =
    store (heap s) i v next.
Proof.
  intros Value Cont. unfold answer, store. cbn [step evalE bind].
  rewrite Value. cbn [bind].
  destruct (bound i (words (heap s) (tier0 128))); [apply Cont|reflexivity].
Qed.

Lemma execute_tail k s : answer k afterSecond s = tailRun k (heap s).
Proof.
  rewrite reserved_tail. unfold tailRun, listCall, afterList, writes, publish.
  apply guarded_step; [reflexivity|]. intros ls a.
  apply guarded_step; [reflexivity|]. intros zero b.
  apply guarded_step; [reflexivity|]. intros succ c.
  apply guarded_step; [reflexivity|]. intros sort d.
  apply store_step; [reflexivity|]. intro t.
  apply store_step; [reflexivity|]. intro u.
  apply store_step; [reflexivity|]. intro v.
  apply store_step; [reflexivity|]. intro w. reflexivity.
Qed.

Theorem finish_pair k c h r :
  finishReserved k c h r =
    match r with Error e => Error e | Ok (_,m) => tailRun k m end.
Proof.
  destruct r as [[x m]|e]; [rewrite second_success; apply execute_tail|reflexivity].
Qed.

Definition room m := 54 < Z.of_nat (List.length (words m (tier0 128))).
Definition written m ls zero sort :=
  let a := set64 m (tier0 128) (W 52) ls in
  let b := set64 a (tier0 128) (W 53) zero in
  let c := set64 b (tier0 128) (W 54) sort in
  set64 c (tier0 128) (W 0) (W 1).

Lemma publish_ok m ls zero sort :
  room m -> publish m ls zero sort = Ok ([W 0],written m ls zero sort).
Proof.
  unfold room, publish, store, bound. rewrite !size_set64.
  intro Room.
  assert (B : forall i, U i <= 54 ->
      (U i <? Z.of_nat (List.length (words m (tier0 128)))) = true).
  { intros i Small. apply Z.ltb_lt. lia. }
  rewrite (B (W 52)), (B (W 53)), (B (W 54)), (B (W 0));
    try reflexivity; vm_compute; discriminate.
Qed.

Lemma room_call k name args m vs t :
  run P k name args m = Ok (vs,t) -> room m -> room t.
Proof.
  unfold run.
  destruct (invoke P (exec P k) name args (State m (localsInit []))) as [[xs u]|e] eqn:Run;
    [|discriminate].
  cbn [bind]. intro Eq. inversion Eq; subst t.
  unfold room. rewrite (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _
    (@fsound_exec P k) Run)) (tier0 128)). exact (fun h => h).
Qed.

Lemma room_walk k start count base m v t :
  walkNames k start count base m = Ok (v,t) -> room m -> room t.
Proof.
  intro Walk. apply (room_call k "rom_names_to" [start;count;base] m [v] t).
  rewrite run_names, Walk. reflexivity.
Qed.

Lemma accept_same k name args m (f g : word -> mem -> answerType) :
  room m -> (forall v t, room t -> f v t = g v t) ->
  accept (run P k name args m) f = accept (run P k name args m) g.
Proof.
  intros Room Step.
  destruct (run P k name args m) as [[vs t]|e] eqn:Run; [|reflexivity].
  cbn [accept]. destruct (tooLarge (hd (W 0) vs)); [reflexivity|].
  apply Step. exact (room_call _ _ _ _ _ _ Run Room).
Qed.

Definition reservedRun k m :=
  accept (listCall k m) (fun ls a =>
  accept (run P k "intern_zero" [] a) (fun zero b =>
  accept (run P k "intern_succ" [zero] b) (fun succ c =>
  accept (run P k "intern_sort" [succ] c) (fun sort d =>
  Ok ([W 0], written d ls zero sort))))).

Theorem reserved_room k m : room m -> tailRun k m = reservedRun k m.
Proof.
  intro Room. unfold tailRun, reservedRun, listCall, afterList.
  apply accept_same; [exact Room|]. intros ls a A.
  apply accept_same; [exact A|]. intros zero b B.
  apply accept_same; [exact B|]. intros succ c C.
  apply accept_same; [exact C|]. intros sort d D.
  exact (publish_ok d ls zero sort D).
Qed.
End AguaLReservedTail.
