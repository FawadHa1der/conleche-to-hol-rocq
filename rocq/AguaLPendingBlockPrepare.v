(** The target guard and the production of recursor types are
    separated by a straight-line fragment. Keep its concrete execution
    and prove preservation of the shape, view and classes pointers. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart019 AguaLPendingBlockPins AguaLPendingBlockLengths.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockPrepare.

Lemma gen_rec_check_prep_code :
  lookup AguaCheckerSourceProgram "gen_rec_check_prep" = Some AguaCheckerSourceFn0609.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Fixpoint frame (x : nat) c :=
  match c with
  | Skip | St64 _ _ _ | Stop _ => true
  | Assign y _ => negb (Nat.eqb x y)
  | Call ys _ _ => negb (existsb (Nat.eqb x) ys)
  | Seq a b | Ite _ a b => frame x a && frame x b
  | _ => false
  end.

Lemma slots s xs vs x :
  existsb (Nat.eqb x) xs = false -> locals (setLocs s xs vs) x = locals s x.
Proof.
  revert s vs. induction xs as [|y ys IH]; intros s vs Clean; [reflexivity|].
  cbn [existsb] in Clean. apply orb_false_iff in Clean as [Head Tail].
  cbn [setLocs]. rewrite IH by exact Tail. cbn [setLoc locals]. rewrite Head. reflexivity.
Qed.

Lemma keeps p k c s sig endState x :
  frame x c = true -> step p k c s = Ok (sig,endState) ->
  sig = Normal /\ locals endState x = locals s x.
Proof.
  revert s sig endState.
  induction c as [|y e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IH| |es|ys name args|e
    |g e|a t i e|d di src si n|d di src si n|y src i e classes|a t i e];
    intros s sig endState Clean Run; cbn [frame] in Clean; try discriminate Clean;
    cbn [step] in Run.
  - injection Run as Signal Last. subst sig endState. split; reflexivity.
  - destruct (evalE e s) as [v|err]; cbn [bind] in Run; [|discriminate].
    injection Run as Signal Last. subst sig endState. split; [reflexivity|].
    apply negb_true_iff in Clean. cbn [setLoc locals]. rewrite Clean. reflexivity.
  - destruct (evalE i s) as [j|err]; cbn [bind] in Run; [|discriminate].
    destruct (evalE e s) as [v|err]; cbn [bind] in Run; [|discriminate].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate].
    injection Run as Signal Last. subst sig endState. split; reflexivity.
  - apply andb_true_iff in Clean as [Ca Cb].
    destruct (step p k a s) as [[r mid]|err] eqn:First; cbn [bind] in Run; [|discriminate].
    destruct (IHa _ _ _ Ca First) as [NormalA Old]. subst r.
    destruct (IHb _ _ _ Cb Run) as [NormalB Next]. exact (conj NormalB (eq_trans Next Old)).
  - apply andb_true_iff in Clean as [Ca Cb].
    destruct (evalC test s) as [[|]|err]; cbn [bind] in Run;
      [exact (IHa _ _ _ Ca Run)|exact (IHb _ _ _ Cb Run)|discriminate].
  - destruct (evalArgs args s) as [ws|err]; cbn [bind] in Run; [|discriminate].
    destruct (invoke p k name ws s) as [[vs after]|err] eqn:CallSite;
      cbn [bind] in Run; [|discriminate].
    injection Run as Signal Last. subst sig endState. split; [reflexivity|].
    apply negb_true_iff in Clean. rewrite slots by exact Clean.
    rewrite (@invoke_locals p k name ws s vs after CallSite). reflexivity.
  - destruct (evalE e s); discriminate.
Qed.


Fixpoint append_code (stmts : list stmt) (tail : stmt) :=
  match stmts with
  | [] => tail
  | a :: rest => Seq a (append_code rest tail)
  end.
Lemma separate_body p k stmts tail s sig t :
  frame 0 (append_code stmts Skip) = true ->
  step p k (append_code stmts tail) s = Ok (sig,t) ->
  exists mid, step p k (append_code stmts Skip) s = Ok (Normal,mid) /\
              step p k tail mid = Ok (sig,t).
Proof.
  revert s. induction stmts as [|a rest IH]; intros s Clean Run.
  - exists s. exact (conj eq_refl Run).
  - cbn [append_code frame] in Clean. apply andb_true_iff in Clean as [Ca Cb].
    cbn [append_code step] in Run.
    destruct (step p k a s) as [[r u]|err] eqn:Head; cbn [bind] in Run; [|discriminate].
    destruct (keeps _ _ _ _ _ _ _ Ca Head) as [Signal _]. subst r.
    destruct (IH u Cb Run) as (mid & Steps & End).
    exists mid. split; [|exact End].
    cbn [append_code step]. rewrite Head. exact Steps.
Qed.

Definition middleCode := [
  (Call [15%nat;16%nat] "class_stream_recs" [(Var 0%nat);(Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 2%Z))));(Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 3%Z))))]);
  (Ite (Compare AguaL.Eq (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 1%Z)))) (Const (W 0%Z))) (Stop (Const (W 257%Z))) Skip);
  (Ite (Compare AguaL.Ne (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 7%Z)))) (Const (W 0%Z))) (Seq (Assign 17%nat (Var 2%nat)) (Seq (Ite (Compare AguaL.Eq (Var 17%nat) (Const (W 0%Z))) (Call [17%nat] "gen_rec_check_any_no_member" [(Var 8%nat);(Var 9%nat)]) Skip) (Seq (Call [18%nat] "block_large_elim_allowed" [(Var 1%nat);(Var 17%nat)]) (Ite (Compare AguaL.Eq (Var 18%nat) (Const (W 0%Z))) (Stop (Const (W 253%Z))) Skip)))) Skip);
  (Call [19%nat;20%nat] "gen_rec_check_former_tys" [(Var 10%nat);(Var 11%nat)]);
  (Call [21%nat;22%nat] "classes_nfs" [(Var 0%nat);(Var 1%nat);(Var 19%nat);(Var 20%nat);(Var 5%nat);(Var 6%nat);(Var 8%nat);(Var 9%nat)]);
  (Call [23%nat;24%nat] "classes_ctors" [(Var 0%nat);(Var 1%nat);(Var 19%nat);(Var 20%nat);(Var 7%nat);(Var 21%nat);(Var 22%nat)]);
  (Call [25%nat] "gen_rec_check_minor_ok" [(Ld64 200%nat (Var 7%nat));(Ld64 200%nat (Binary BAdd (Var 7%nat) (Const (W 1%Z))));(Var 23%nat);(Var 24%nat)]);
  (Ite (Compare AguaL.Eq (Var 25%nat) (Const (W 0%Z))) (Stop (Const (W 285%Z))) Skip);
  (Call [26%nat;27%nat] "gen_rec_check_former_tys_c" [(Var 0%nat);(Var 10%nat);(Var 11%nat);(Var 21%nat);(Var 22%nat)]);
  (Call [28%nat] "struct_elim_level" [(Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 5%Z))));(Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 7%Z))))]);
  (Call [29%nat] "iw_alloc" [(Const (W 14%Z))]);
  (St64 200%nat (Var 29%nat) (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 4%Z)))));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 1%Z))) (Var 3%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 2%Z))) (Var 4%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 3%Z))) (Var 21%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 4%Z))) (Var 22%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 5%Z))) (Var 26%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 6%Z))) (Var 27%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 7%Z))) (Ld64 200%nat (Var 7%nat)));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 8%Z))) (Ld64 200%nat (Binary BAdd (Var 7%nat) (Const (W 1%Z)))));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 9%Z))) (Var 23%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 10%Z))) (Var 24%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 11%Z))) (Var 28%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 12%Z))) (Const (W 0%Z)));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 13%Z))) (Const (W 0%Z)));
  (Call [30%nat;31%nat;32%nat] "class_gen_prefix_binders" [(Var 29%nat)]);
  (Ite (Compare AguaL.Eq (Var 30%nat) (Const (W 0%Z))) (Stop (Const (W 0%Z))) Skip);
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 12%Z))) (Var 31%nat));
  (St64 200%nat (Binary BAdd (Var 29%nat) (Const (W 13%Z))) (Var 32%nat))].
Definition finishCode := Seq (Call [33%nat;34%nat] "class_rec_tys_ok" [(Var 0%nat);(Var 29%nat);(Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 1%Z))));(Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 2%Z))));(Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 3%Z))));(Var 15%nat);(Var 16%nat);(Ld64 200%nat (Binary BAdd (Var 7%nat) (Const (W 2%Z))));(Ld64 200%nat (Binary BAdd (Var 7%nat) (Const (W 3%Z))))]) (Return [(Var 29%nat);(Var 33%nat);(Var 34%nat)]).
Definition prepBody :=
  (Seq (Ite (Compare AguaL.Ult (Binary BAdd (Len64 200%nat) (Const (W 5%Z))) (Const (W 5%Z))) (Stop (Const (W 0%Z))) Skip)
  (Seq (Ite (Compare AguaL.Ult (Binary BAdd (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 4%Z)))) (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 1%Z))))) (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 4%Z))))) (Stop (Const (W 0%Z))) Skip)
  (Seq (Ite (Compare AguaL.Ult (Binary BAdd (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 4%Z)))) (Ld64 200%nat (Binary BAdd (Var 7%nat) (Const (W 1%Z))))) (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 4%Z))))) (Stop (Const (W 0%Z))) Skip)
  (Seq (Call [14%nat] "target_rec_pins" [(Var 1%nat);(Var 12%nat);(Var 13%nat)])
    (append_code middleCode finishCode))))).
Lemma same_body : body AguaCheckerSourceFn0609 = prepBody.
Proof. reflexivity. Qed.
Lemma middle0 : frame 0 (append_code middleCode Skip) = true.
Proof. reflexivity. Qed.
Lemma middle1 : frame 1 (append_code middleCode Skip) = true.
Proof. reflexivity. Qed.
Lemma middle7 : frame 7 (append_code middleCode Skip) = true.
Proof. reflexivity. Qed.
Local Opaque middleCode append_code.

Import AguaLPendingBlockPins.
Definition Prepared fuel v shape nested a b c d classes e f g h src n m values t nf nc nr nrT majorT :=
  exists k pins after mid endLocals,
    fuel = Datatypes.S k /\
    run AguaCheckerSourceProgram k "target_rec_pins" [shape;src;n] m = Ok (pins,after) /\
    Samples k shape src n m nf nc nr /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) (append_code middleCode Skip)
      (setLoc (State after (localsInit [v;shape;nested;a;b;c;d;classes;e;f;g;h;src;n]))
        14 (hd (W 0) pins)) = Ok (Normal,mid) /\
    ld64 (heap mid) (tier0 200) (add shape (W 3)) = Ok nrT /\
    ld64 (heap mid) (tier0 200) (add classes (W 3)) = Ok majorT /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) finishCode mid =
      Ok (Returned values,State t endLocals).

Theorem prepare fuel v shape nested a b c d classes e f g h src n m values t :
  run AguaCheckerSourceProgram fuel "gen_rec_check_prep" [v;shape;nested;a;b;c;d;classes;e;f;g;h;src;n] m = Ok (values,t) ->
  exists nf nc nr nrT majorT,
    Prepared fuel v shape nested a b c d classes e f g h src n m values t nf nc nr nrT majorT /\
    U nf + U nc + U nr = U n /\ U (hd (W 0) (tl (tl values))) = U nrT /\ U nrT <= U majorT.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ gen_rec_check_prep_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & StateEq).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. rewrite same_body in Body. unfold prepBody in Body. reduce_body Body.
  destruct (U (add (len64 m (tier0 200)) (W 5)) <? U (W 5)); reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [lhs|err] eqn:Shape4;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [rhs|err];
      reduce_body Body; [|discriminate]
  end.

  try (rewrite Shape4 in Body; reduce_body Body).
  destruct (U (add lhs rhs) <? U lhs); reduce_body Body; [discriminate|].
  try (rewrite Shape4 in Body; reduce_body Body).
  destruct (ld64 m (tier0 200) (add classes (W 1))) as [pb|err];
    reduce_body Body; [|discriminate].
  try (rewrite Shape4 in Body; reduce_body Body).
  destruct (U (add lhs pb) <? U lhs); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "target_rec_pins" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "target_rec_pins" zzArgs zzHeap) as [[pins after]|err] eqn:Pins;
        reduce_body Body; [|discriminate]
  end.
  destruct (samples _ _ _ _ _ _ _ Pins) as (nf & nc & nr & Read & Width).
  destruct (separate_body _ _ middleCode finishCode _ _ _ middle0 Body)
    as (mid & Middle & Finish).
  destruct (keeps _ _ _ _ _ _ _ middle0 Middle) as [_ View].
  destruct (keeps _ _ _ _ _ _ _ middle1 Middle) as [_ Shape].
  destruct (keeps _ _ _ _ _ _ _ middle7 Middle) as [_ Classes].
  cbn [setLoc locals localsInit nth Nat.eqb] in View, Shape, Classes.
  clear Body. pose proof Finish as Body. unfold finishCode in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nforms|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recs|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nrT|err] eqn:NrT;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [majorRows|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [majorT|err] eqn:MajorT;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_rec_tys_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_rec_tys_ok" zzArgs zzHeap) as [[cv final]|err] eqn:Types;
        reduce_body Body; [|discriminate]
  end.
  destruct (AguaLPendingBlockLengths.types _ _ _ _ _ _ _ _ _ _ _ _ _ Types)
    as (Length & _ & Enough).
  rewrite Shape in NrT. rewrite Classes in MajorT.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc] in StateEq.
  subst t. rewrite Result. cbn [retVal hd tl].
  exists nf, nc, nr, nrT, majorT. split; [|exact (conj Width (conj Length Enough))].
  exists k, pins, after, mid.
  eexists. split; [reflexivity|]. split; [exact Pins|]. split; [exact Read|].
  split; [exact Middle|]. split; [exact NrT|]. split; [exact MajorT|exact Finish].
Qed.

End AguaLPendingBlockPrepare.
Print Assumptions AguaLPendingBlockPrepare.keeps
  AguaLPendingBlockPrepare.separate_body
  AguaLPendingBlockPrepare.prepare.
