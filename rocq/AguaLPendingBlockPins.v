(** The target name guard is also a width guard. Its accepted raw
    split supplies exactly the former and recursor lengths. The flattened
    constructor list must have the length of the middle raw segment. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart042 AguaCheckerSourcePart047 AguaCheckerSourcePart051 AguaLPendingBlockSplit AguaLPendingBlockRecord AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockPins.

Lemma sl_eq_code :
  lookup AguaCheckerSourceProgram "sl_eq" = Some AguaCheckerSourceFn1511.
Proof. reflexivity. Qed.
Lemma ptr_list_names_code :
  lookup AguaCheckerSourceProgram "ptr_list_names" = Some AguaCheckerSourceFn1363.
Proof. reflexivity. Qed.
Lemma target_rec_pins_split_code :
  lookup AguaCheckerSourceProgram "target_rec_pins_split" = Some AguaCheckerSourceFn1638.
Proof. reflexivity. Qed.
Lemma target_rec_pins_code :
  lookup AguaCheckerSourceProgram "target_rec_pins" = Some AguaCheckerSourceFn1636.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Import AguaLPendingBlockRecord AguaLPendingBlockSplit AguaLFrontIdGet.

Theorem match_size fuel xs nx ys ny m values t :
  run AguaCheckerSourceProgram fuel "sl_eq" [xs;nx;ys;ny] m = Ok (values,t) ->
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  nx = ny.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_eq_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1511 body] in Body. reduce_body Body.
  destruct (X64Words.eqb nx ny) eqn:Test; reduce_body Body.
  { intro OK. apply X64Words.eqb_spec. exact Test. }
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
Qed.

Theorem names_size fuel xs n m values t :
  run AguaCheckerSourceProgram fuel "ptr_list_names" [xs;n] m = Ok (values,t) ->
  hd (W 0) (tl values) = n.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ ptr_list_names_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1363 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_alloc" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_alloc" zzArgs zzHeap) as [[ptr mptr]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "ptr_names_copy" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "ptr_names_copy" zzArgs zzHeap) as [[out mout]|err];
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  reflexivity.
Qed.

Definition Flatten fuel shape nf nr src n m nc :=
  exists k fields data ctors endC,
    fuel = Datatypes.S k /\
    run AguaCheckerSourceProgram k "block_split" [src;n] m = Ok (fields,data) /\
    X64Words.eqb (hd (W 0) fields) (W 0) = false /\
    ld64 data (tier0 200) (add (hd (W 0) (tl fields)) (W 1)) = Ok nf /\
    ld64 data (tier0 200) (add (hd (W 0) (tl fields)) (W 5)) = Ok nr /\
    run AguaCheckerSourceProgram k "block_shape_all_ctors" [shape] data = Ok (ctors,endC) /\
    hd (W 0) (tl ctors) = nc.

Theorem width fuel shape nf nr src n m values t :
  run AguaCheckerSourceProgram fuel "target_rec_pins_split" [shape;nf;nr;src;n] m = Ok (values,t) ->
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  exists nc, Flatten fuel shape nf nr src n m nc /\ U nf + U nc + U nr = U n.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ target_rec_pins_split_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1638 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_split" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_split" zzArgs zzHeap) as [[fields data]|err] eqn:SplitCall;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) fields) (W 0)) eqn:Found; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nf0|err] eqn:Former;
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb nf0 nf) eqn:FormerEq; reduce_body Body.
  2: { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nr0|err] eqn:Recursor;
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb nr0 nr) eqn:RecEq; reduce_body Body.
  2: { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nc|err] eqn:Constructor;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_all_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_all_ctors" zzArgs zzHeap) as [[ctors endC]|err] eqn:All;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "ptr_list_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "ptr_list_names" zzArgs zzHeap) as [[lefts mlefts]|err] eqn:Left;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "ptr_list_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "ptr_list_names" zzArgs zzHeap) as [[rights mrights]|err] eqn:Right;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_eq" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_eq" zzArgs zzHeap) as [[answer manswer]|err] eqn:CompareCall;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  intro OK. apply X64Words.eqb_spec in FormerEq, RecEq. subst nf0 nr0.
  pose proof (match_size _ _ _ _ _ _ _ _ CompareCall OK) as Equal.
  rewrite (names_size _ _ _ _ _ _ Left), (names_size _ _ _ _ _ _ Right) in Equal.
  exists nc. split.
  - exists k, fields, data, ctors, endC.
    exact (conj eq_refl (conj SplitCall (conj Found
      (conj Former (conj Recursor (conj All Equal)))))).
  - destruct (split_rows _ _ _ _ _ _ SplitCall Found) as (_ & _ & Sum).
    unfold cell in Sum.
    rewrite (front_id_ld64 _ _ _ _ Former), (front_id_ld64 _ _ _ _ Constructor),
      (front_id_ld64 _ _ _ _ Recursor) in Sum. exact Sum.
Qed.

Definition Samples fuel shape src n m nf nc nr :=
  exists k lps first names second aux third named fourth pins fifth verdict sixth,
    fuel = Datatypes.S k /\
    ld64 m (tier0 200) (add shape (W 3)) = Ok nr /\
    run AguaCheckerSourceProgram k "block_rec_lps_ok" [shape] m = Ok (lps,first) /\
    run AguaCheckerSourceProgram k "block_rec_names_unreserved"
      [AguaLPendingBlockRecord.cell m (add shape (W 2));nr] first = Ok (names,second) /\
    ld64 second (tier0 200) (add shape (W 1)) = Ok nf /\
    run AguaCheckerSourceProgram k "block_rec_split_own_aux"
      [cell m (add shape (W 2));nr;nf] second = Ok (aux,third) /\
    run AguaCheckerSourceProgram k "block_rec_name_set_ok"
      [cell third shape;nf;hd (W 0) aux;hd (W 0) (tl aux)] third = Ok (named,fourth) /\
    run AguaCheckerSourceProgram k "target_rec_pins_names"
      [cell third shape;nf;cell m (add shape (W 2));nr;
       hd (W 0) (tl (tl aux));hd (W 0) (tl (tl (tl aux)))] fourth = Ok (pins,fifth) /\
    run AguaCheckerSourceProgram k "target_rec_pins_split"
      [shape;nf;nr;src;n] fifth = Ok (verdict,sixth) /\
    Flatten k shape nf nr src n fifth nc.

Theorem samples fuel shape src n m values t :
  run AguaCheckerSourceProgram fuel "target_rec_pins" [shape;src;n] m = Ok (values,t) ->
  exists nf nc nr, Samples fuel shape src n m nf nc nr /\ U nf + U nc + U nr = U n.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ target_rec_pins_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1636 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recs|err] eqn:Recs;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nr|err] eqn:Recursor;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_lps_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_lps_ok" zzArgs zzHeap) as [[lps first]|err] eqn:Lps;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) lps) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_names_unreserved" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_names_unreserved" zzArgs zzHeap) as [[names second]|err] eqn:Names;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) names) (W 0)); reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nf|err] eqn:Former;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_split_own_aux" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_split_own_aux" zzArgs zzHeap) as [[aux third]|err] eqn:Aux;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [rows|err] eqn:Rows;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_name_set_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_name_set_ok" zzArgs zzHeap) as [[named fourth]|err] eqn:Named;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) named) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "target_rec_pins_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "target_rec_pins_names" zzArgs zzHeap) as [[pins fifth]|err] eqn:Pins;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) pins) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "target_rec_pins_split" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "target_rec_pins_split" zzArgs zzHeap) as [[verdict sixth]|err] eqn:Width;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) verdict) (W 0)) eqn:Good; reduce_body Body; [discriminate|].
  destruct (width _ _ _ _ _ _ _ _ _ Width Good) as (nc & Split & Sum).
  exists nf, nc, nr. split; [|exact Sum].
  exists k, lps, first, names, second, aux, third, named, fourth, pins, fifth, verdict, sixth.
  unfold cell. rewrite (front_id_ld64 _ _ _ _ Recs), (front_id_ld64 _ _ _ _ Rows).
  exact (conj eq_refl (conj Recursor (conj Lps (conj Names (conj Former
    (conj Aux (conj Named (conj Pins (conj Width Split))))))))).
Qed.

End AguaLPendingBlockPins.
Print Assumptions AguaLPendingBlockPins.match_size
  AguaLPendingBlockPins.names_size
  AguaLPendingBlockPins.width
  AguaLPendingBlockPins.samples.
