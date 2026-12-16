(** Concrete reads for the former count, the recursive constructor
    groups, and the recursor samples. The pass header carries the view
    directly from check_block_inds to check_block_tail. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart005 AguaCheckerSourcePart006 AguaLPendingBlockRecord AguaLPendingBlockLengths AguaLPendingBlockGen AguaLPendingBlockPush AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockSites.

Lemma check_block_pass_code :
  lookup AguaCheckerSourceProgram "check_block_pass" = Some AguaCheckerSourceFn0196.
Proof. reflexivity. Qed.
Lemma check_block_tail_code :
  lookup AguaCheckerSourceProgram "check_block_tail" = Some AguaCheckerSourceFn0205.
Proof. reflexivity. Qed.
Lemma check_block_code :
  lookup AguaCheckerSourceProgram "check_block" = Some AguaCheckerSourceFn0180.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Import AguaLPendingBlockRecord AguaLPendingBlockGen AguaLPendingBlockPush AguaLFrontIdGet.

Definition Phase fuel v shape raw m values t forms :=
  run AguaCheckerSourceProgram fuel "check_block_pass" [v;shape;raw] m = Ok (values,t) /\
  ld64 m (tier0 200) (add shape (W 1)) = Ok forms.


Theorem pass_field fuel v shape raw m values t :
  run AguaCheckerSourceProgram fuel "check_block_pass" [v;shape;raw] m = Ok (values,t) ->
  exists forms, Phase fuel v shape raw m values t forms /\
    U (cell t (hd (W 0) values)) = U v + U forms.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_pass_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & StateEq).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0196 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_inds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_inds" zzArgs zzHeap) as [[inductives minductives]|err] eqn:Ind;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "flush_caches" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "flush_caches" zzArgs zzHeap) as [[flush mflush]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [members|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nm|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_ctors" zzArgs zzHeap) as [[ctors mctors]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_nest_ctx" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_nest_ctx" zzArgs zzHeap) as [[ctx mctx]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [own|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nown|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_classes" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_classes" zzArgs zzHeap) as [[classes mclasses]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_positivity" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_positivity" zzArgs zzHeap) as [[positive mpositive]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_seeds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_seeds" zzArgs zzHeap) as [[seeds mseeds]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "nest_seeds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "nest_seeds" zzArgs zzHeap) as [[nest mnest]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [off1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [len1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [off2|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [len2|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_pass_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_pass_rec" zzArgs zzHeap) as [[out mout]|err] eqn:RecordCall;
        reduce_body Body; [|discriminate]
  end.
  destruct (AguaLPendingBlockLengths.install _ _ _ _ _ _ _ Ind)
    as (forms & Count & _ & Installed).
  exists forms. split; [exact (conj Run Count)|].
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
  subst t. rewrite Result. cbn [retVal hd tl].
  rewrite (pass_record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RecordCall). exact Installed.
Qed.

Definition TailSite fuel src n pass m ctors nf nc nr nrT majorT majorR :=
  exists k v shape a b c d idx sorted np groups ng pushed next flush clean
      p0 p1 nested ready,
    fuel = Datatypes.S k /\
    ld64 m (tier0 200) pass = Ok v /\
    ld64 m (tier0 200) (add pass (W 3)) = Ok shape /\
    ld64 m (tier0 200) shape = Ok a /\
    ld64 m (tier0 200) (add shape (W 1)) = Ok b /\
    ld64 m (tier0 200) (add pass (W 1)) = Ok c /\
    ld64 m (tier0 200) (add pass (W 2)) = Ok d /\
    run AguaCheckerSourceProgram k "check_block_idx_sorts" [v;shape;a;b;c;d] m = Ok (idx,sorted) /\
    ld64 sorted (tier0 200) (add shape (W 4)) = Ok np /\
    ld64 sorted (tier0 200) (add pass (W 4)) = Ok groups /\
    ld64 sorted (tier0 200) (add pass (W 5)) = Ok ng /\
    run AguaCheckerSourceProgram k "cons_block_ctors" [np;groups;ng;v] sorted = Ok (pushed,next) /\
    Groups k np groups ng v sorted pushed next ctors /\
    run AguaCheckerSourceProgram k "flush_caches" [] next = Ok (flush,clean) /\
    ld64 clean (tier0 200) (add pass (W 8)) = Ok p0 /\
    ld64 clean (tier0 200) (add pass (W 9)) = Ok p1 /\
    run AguaCheckerSourceProgram k "block_nested_bit" [shape;p0;p1] clean = Ok (nested,ready) /\
    RecSite k src n pass shape (hd (W 0) pushed) (hd (W 0) nested) ready nf nc nr nrT majorT majorR.

Theorem tail fuel src n pass m values t :
  run AguaCheckerSourceProgram fuel "check_block_tail" [src;n;pass] m = Ok (values,t) ->
  exists ctors nf nc nr nrT majorT majorR,
    TailSite fuel src n pass m ctors nf nc nr nrT majorT majorR /\
    U nf + U nc + U nr = U n /\ U nrT <= U majorT /\
    U (hd (W 0) values) = U (cell m pass) + ctors + Z.min (U nrT) (U majorR).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_tail_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0205 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [v|err] eqn:View;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [shape|err] eqn:Shape;
      reduce_body Body; [|discriminate]
  end.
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
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_idx_sorts" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_idx_sorts" zzArgs zzHeap) as [[idx sorted]|err] eqn:Idx;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [np|err] eqn:NP;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [groups|err] eqn:Rows;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ng|err] eqn:Count;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_block_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_block_ctors" zzArgs zzHeap) as [[pushed next]|err] eqn:Push;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "flush_caches" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "flush_caches" zzArgs zzHeap) as [[flush clean]|err] eqn:Flush;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p0|err] eqn:P0;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [p1|err] eqn:P1;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_nested_bit" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_nested_bit" zzArgs zzHeap) as [[nested ready]|err] eqn:Nested;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_tail_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_tail_rec" zzArgs zzHeap) as [[out mout]|err] eqn:Rec;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  destruct (grouped _ _ _ _ _ _ _ _ Push) as (ctors & RowsRead & Width).
  destruct (AguaLPendingBlockGen.install _ _ _ _ _ _ _ _ _ _ Rec) as
    (nf & nc & nr & nrT & majorT & majorR & Site & Sum & Enough & Increment).
  exists ctors, nf, nc, nr, nrT, majorT, majorR. split.
  - exists k, v, shape, a, b, c, d, idx, sorted, np, groups, ng, pushed, next, flush, clean,
      p0, p1, nested, ready.
    split; [reflexivity|].
    split; [exact View|]. split; [exact Shape|]. split; [exact A|]. split; [exact B|].
    split; [exact C|]. split; [exact D|]. split; [exact Idx|]. split; [exact NP|].
    split; [exact Rows|]. split; [exact Count|]. split; [exact Push|]. split; [exact RowsRead|].
    split; [exact Flush|]. split; [exact P0|]. split; [exact P1|]. split; [exact Nested|exact Site].
  - split; [exact Sum|]. split; [exact Enough|].
    unfold cell. rewrite (front_id_ld64 _ _ _ _ View), Increment, Width. reflexivity.
Qed.

Definition Sites fuel v src n shape m forms ctors nf nc nr nrT majorT majorR :=
  exists k caps m1 names m2 members m3 first m4 second m5 flush m6 raw m7 pass m8,
    fuel = Datatypes.S k /\
    run AguaCheckerSourceProgram k "block_shape_all_ctors" [shape] m = Ok (caps,m1) /\
    run AguaCheckerSourceProgram k "block_caps_ctor_names" [hd (W 0) caps;hd (W 0) (tl caps)]
      m1 = Ok (names,m2) /\
    run AguaCheckerSourceProgram k "block_shape_member_names" [shape] m2 = Ok (members,m3) /\
    run AguaCheckerSourceProgram k "sl_nodup" [hd (W 0) names;hd (W 0) (tl names)]
      m3 = Ok (first,m4) /\
    run AguaCheckerSourceProgram k "sl_nodup" [hd (W 0) members;hd (W 0) (tl members)]
      m4 = Ok (second,m5) /\
    run AguaCheckerSourceProgram k "flush_caches" [] m5 = Ok (flush,m6) /\
    run AguaCheckerSourceProgram k "block_raw_rec" [shape] m6 = Ok (raw,m7) /\
    Phase k v shape (hd (W 0) raw) m7 pass m8 forms /\
    TailSite k src n (hd (W 0) pass) m8 ctors nf nc nr nrT majorT majorR.

Theorem sites fuel v src n shape m values t :
  run AguaCheckerSourceProgram fuel "check_block" [v;src;n;shape] m = Ok (values,t) ->
  exists forms ctors nf nc nr nrT majorT majorR,
    Sites fuel v src n shape m forms ctors nf nc nr nrT majorT majorR /\
    U nf + U nc + U nr = U n /\ U nrT <= U majorT /\
    U (hd (W 0) values) = U v + U forms + ctors + Z.min (U nrT) (U majorR).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0180 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_all_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_all_ctors" zzArgs zzHeap) as [[caps m1]|err] eqn:Caps;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_caps_ctor_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_caps_ctor_names" zzArgs zzHeap) as [[names m2]|err] eqn:Names;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_member_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_member_names" zzArgs zzHeap) as [[members m3]|err] eqn:Members;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_nodup" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_nodup" zzArgs zzHeap) as [[first m4]|err] eqn:First;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_nodup" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_nodup" zzArgs zzHeap) as [[second m5]|err] eqn:Second;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) first) (W 0)); reduce_body Body; [discriminate|].
  destruct (X64Words.eqb (hd (W 0) second) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "flush_caches" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "flush_caches" zzArgs zzHeap) as [[flush m6]|err] eqn:Flush;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_raw_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_raw_rec" zzArgs zzHeap) as [[raw m7]|err] eqn:Raw;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_pass" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_pass" zzArgs zzHeap) as [[pass m8]|err] eqn:Pass;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_tail" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_tail" zzArgs zzHeap) as [[out mout]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  destruct (pass_field _ _ _ _ _ _ _ Pass) as (forms & Fields & Brought).
  destruct (tail _ _ _ _ _ _ _ Tail) as
    (ctors & nf & nc & nr & nrT & majorT & majorR & Location & Width & Enough & Increment).
  exists forms, ctors, nf, nc, nr, nrT, majorT, majorR. split.
  - exists k, caps, m1, names, m2, members, m3, first, m4, second, m5, flush, m6, raw, m7, pass, m8.
    split; [reflexivity|]. split; [exact Caps|]. split; [exact Names|].
    split; [exact Members|]. split; [exact First|]. split; [exact Second|].
    split; [exact Flush|]. split; [exact Raw|]. split; [exact Fields|exact Location].
  - split; [exact Width|]. split; [exact Enough|]. rewrite Increment, Brought. reflexivity.
Qed.

End AguaLPendingBlockSites.
Print Assumptions AguaLPendingBlockSites.pass_field
  AguaLPendingBlockSites.tail
  AguaLPendingBlockSites.sites.
