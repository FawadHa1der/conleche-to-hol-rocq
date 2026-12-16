(** Actual recursor generation restores the temporary view, compares
    raw lengths, and generates the minimum of the produced type count
    and the current major count. Keep both observation sites explicit. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart006 AguaCheckerSourcePart018 AguaLPendingBlockPrepare AguaLPendingBlockLengths AguaLPendingBlockTemps AguaLPendingBlockPush AguaLPendingBlockTables.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockGen.

Lemma gen_rec_check_code :
  lookup AguaCheckerSourceProgram "gen_rec_check" = Some AguaCheckerSourceFn0603.
Proof. reflexivity. Qed.
Lemma check_block_rec_code :
  lookup AguaCheckerSourceProgram "check_block_rec" = Some AguaCheckerSourceFn0202.
Proof. reflexivity. Qed.
Lemma check_block_tail_rec_code :
  lookup AguaCheckerSourceProgram "check_block_tail_rec" = Some AguaCheckerSourceFn0206.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Import AguaLPendingBlockPrepare.
Definition Generation fuel v shape nested a b c d classes e f g h src n m nf nc nr nrT majorT majorR :=
  exists k prepared ready majors num temp next clear after,
    fuel = Datatypes.S k /\
    run AguaCheckerSourceProgram k "gen_rec_check_prep"
      [v;shape;nested;a;b;c;d;classes;e;f;g;h;src;n] m = Ok (prepared,ready) /\
    Prepared k v shape nested a b c d classes e f g h src n m prepared ready nf nc nr nrT majorT /\
    ld64 ready (tier0 200) (add classes (W 2)) = Ok majors /\
    ld64 ready (tier0 200) (add classes (W 3)) = Ok num /\
    run AguaCheckerSourceProgram k "class_fe_r"
      [shape;hd (W 0) (tl prepared);hd (W 0) (tl (tl prepared));majors;num;v] ready =
      Ok (temp,next) /\
    run AguaCheckerSourceProgram k "flush_caches" [] next = Ok (clear,after) /\
    ld64 after (tier0 200) (add classes (W 3)) = Ok majorR.

Theorem generate fuel v shape nested a b c d classes e f g h src n m values t :
  run AguaCheckerSourceProgram fuel "gen_rec_check" [v;shape;nested;a;b;c;d;classes;e;f;g;h;src;n] m = Ok (values,t) ->
  exists nf nc nr nrT majorT majorR,
    Generation fuel v shape nested a b c d classes e f g h src n m nf nc nr nrT majorT majorR /\
    U nf + U nc + U nr = U n /\ U nrT <= U majorT /\
    U (hd (W 0) values) = U v /\ U (hd (W 0) (tl (tl values))) = Z.min (U nrT) (U majorR).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ gen_rec_check_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0603 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "gen_rec_check_prep" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "gen_rec_check_prep" zzArgs zzHeap) as [[prepared ready]|err] eqn:Prep;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [majors|err] eqn:Majors;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [num|err] eqn:Num;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_fe_r" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_fe_r" zzArgs zzHeap) as [[temp next]|err] eqn:Temp;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "flush_caches" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "flush_caches" zzArgs zzHeap) as [[clearResult after]|err] eqn:Flush;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [majorsR|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [majorR|err] eqn:MajorR;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_recs_rules_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_recs_rules_ok" zzArgs zzHeap) as [[rules mrules]|err] eqn:Rules;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "gen_rec_check_pop_all" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "gen_rec_check_pop_all" zzArgs zzHeap) as [[restored mrestored]|err] eqn:Restore;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "flush_caches" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "flush_caches" zzArgs zzHeap) as [[flush mflush]|err];
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  destruct (prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prep) as
    (nf & nc & nr & nrT & majorT & Site & Width & Length & Enough).
  pose proof (AguaLPendingBlockTemps.temporary _ _ _ _ _ _ _ _ _ _ Temp) as Count.
  pose proof (U_range v) as View.
  assert (CanPop : U (hd (W 0) (tl (tl temp))) <= U (hd (W 0) temp)) by lia.
  exists nf, nc, nr, nrT, majorT, majorR. split.
  - exists k, prepared, ready, majors, num, temp, next, clearResult, after.
    exact (conj eq_refl (conj Prep (conj Site (conj Majors
      (conj Num (conj Temp (conj Flush MajorR))))))).
  - split; [exact Width|]. split; [exact Enough|]. split.
    + rewrite (AguaLPendingBlockTemps.restore _ _ _ _ _ _ _ Restore CanPop). lia.
    + rewrite (AguaLPendingBlockLengths.rules _ _ _ _ _ _ _ _ _ _ _ Rules), Length. reflexivity.
Qed.

Theorem wrapper fuel v shape nested a b c d classes e f src n g h m values t :
  run AguaCheckerSourceProgram fuel "check_block_rec" [v;shape;nested;a;b;c;d;classes;e;f;src;n;g;h] m = Ok (values,t) ->
  exists k nf nc nr nrT majorT majorR,
    fuel = Datatypes.S k /\
    Generation k v shape nested a b c d classes e f g h src n m nf nc nr nrT majorT majorR /\
    U nf + U nc + U nr = U n /\ U nrT <= U majorT /\
    U (hd (W 0) values) = U v /\ U (hd (W 0) (tl (tl values))) = Z.min (U nrT) (U majorR).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_rec_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0202 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "gen_rec_check" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "gen_rec_check" zzArgs zzHeap) as [[out mout]|err] eqn:Generate;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  destruct (generate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Generate) as
    (nf & nc & nr & nrT & majorT & majorR & Site & Count).
  exists k, nf, nc, nr, nrT, majorT, majorR. exact (conj eq_refl (conj Site Count)).
Qed.

Definition RecSite fuel src n pass shape v nested m nf nc nr nrT majorT majorR :=
  exists k a b c d classes e f g h,
    fuel = Datatypes.S (Datatypes.S k) /\
    ld64 m (tier0 200) (add pass (W 12)) = Ok a /\
    ld64 m (tier0 200) (add pass (W 13)) = Ok b /\
    ld64 m (tier0 200) (add pass (W 17)) = Ok c /\
    ld64 m (tier0 200) (add pass (W 18)) = Ok d /\
    ld64 m (tier0 200) (add pass (W 14)) = Ok classes /\
    ld64 m (tier0 200) (add pass (W 15)) = Ok e /\
    ld64 m (tier0 200) (add pass (W 16)) = Ok f /\
    ld64 m (tier0 200) (add pass (W 1)) = Ok g /\
    ld64 m (tier0 200) (add pass (W 2)) = Ok h /\
    Generation k v shape nested a b c d classes e f g h src n m nf nc nr nrT majorT majorR.

Theorem install fuel src n pass shape v nested m values t :
  run AguaCheckerSourceProgram fuel "check_block_tail_rec" [src;n;pass;shape;v;nested] m = Ok (values,t) ->
  exists nf nc nr nrT majorT majorR,
    RecSite fuel src n pass shape v nested m nf nc nr nrT majorT majorR /\
    U nf + U nc + U nr = U n /\ U nrT <= U majorT /\
    U (hd (W 0) values) = U v + Z.min (U nrT) (U majorR).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_tail_rec_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0206 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [a|err] eqn:A;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [b|err] eqn:B;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [c|err] eqn:C;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [d|err] eqn:D;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [classes|err] eqn:Classes;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [e|err] eqn:E;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [f|err] eqn:F;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [g|err] eqn:G;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [h|err] eqn:H;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_rec" zzArgs zzHeap) as [[recs mrecs]|err] eqn:Rec;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_block_recs_tf" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_block_recs_tf" zzArgs zzHeap) as [[installed minstalled]|err] eqn:Pushed;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p0|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p4|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p5|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p6|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p7|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_tables" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_tables" zzArgs zzHeap) as [[out mout]|err] eqn:Tables;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  destruct (wrapper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rec) as
    (j & nf & nc & nr & nrT & majorT & majorR & Depth & Site & Width & Enough & View & Length).
  exists nf, nc, nr, nrT, majorT, majorR. split.
  - exists j, a, b, c, d, classes, e, f, g, h.
    split; [rewrite Depth; reflexivity|].
    exact (conj A (conj B (conj C (conj D (conj Classes
      (conj E (conj F (conj G (conj H Site))))))))).
  - split; [exact Width|]. split; [exact Enough|].
    rewrite (AguaLPendingBlockTables.tables _ _ _ _ _ _ _ _ _ _ _ _ Tables),
      (AguaLPendingBlockPush.recursors _ _ _ _ _ _ _ _ _ _ Pushed), View, Length. reflexivity.
Qed.

End AguaLPendingBlockGen.
Print Assumptions AguaLPendingBlockGen.generate
  AguaLPendingBlockGen.wrapper
  AguaLPendingBlockGen.install.
