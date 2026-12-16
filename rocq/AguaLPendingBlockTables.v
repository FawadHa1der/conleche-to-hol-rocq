(** The metadata pass returns its incoming environment view, even
    when the singleton branch actually writes a projection table. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart006 AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockTables.

Lemma check_struct_proj_table_code :
  lookup AguaCheckerSourceProgram "check_struct_proj_table" = Some AguaCheckerSourceFn0234.
Proof. reflexivity. Qed.
Lemma check_block_tables_one_code :
  lookup AguaCheckerSourceProgram "check_block_tables_one" = Some AguaCheckerSourceFn0204.
Proof. reflexivity. Qed.
Lemma check_block_tables_code :
  lookup AguaCheckerSourceProgram "check_block_tables" = Some AguaCheckerSourceFn0203.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Theorem metadata fuel name ctor lps nl np fields extra guards ng cv v m values t :
  run AguaCheckerSourceProgram fuel "check_struct_proj_table" [name;ctor;lps;nl;np;fields;extra;guards;ng;cv;v] m = Ok (values,t) ->
  hd (W 0) values = v.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_struct_proj_table_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0234 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [arg|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "struct_proj_bodies" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "struct_proj_bodies" zzArgs zzHeap) as [[bodies mbodies]|err];
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) bodies) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_struct_proj_table_scoped" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_struct_proj_table_scoped" zzArgs zzHeap) as [[scope mscope]|err];
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) (tl (tl bodies))) fields); reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) scope) (W 1)); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "env_find" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_find" zzArgs zzHeap) as [[found mfound]|err];
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) found) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "find_table" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "find_table" zzArgs zzHeap) as [[table mtable]|err];
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) table) (W 0)); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "er_from_iw" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "er_from_iw" zzArgs zzHeap) as [[levels mlevels]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "er_from_iw" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "er_from_iw" zzArgs zzHeap) as [[projs mprojs]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "er_from_iw" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "er_from_iw" zzArgs zzHeap) as [[flags mflags]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "erec_alloc" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "erec_alloc" zzArgs zzHeap) as [[recordData mrecordData]|err];
        reduce_body Body; [|discriminate]
  end.
  do 13 match type of Body with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "env_push_table" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_push_table" zzArgs zzHeap) as [[answer manswer]|err];
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  reflexivity.
Qed.

Theorem singleton fuel shape row listA listB v m values t :
  run AguaCheckerSourceProgram fuel "check_block_tables_one" [shape;row;listA;listB;v] m = Ok (values,t) ->
  hd (W 0) values = v.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_tables_one_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0204 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [data1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ctor|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [fields|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [data2|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [aux1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [aux2|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [np|err];
      reduce_body Body; [|discriminate]
  end.

  first [match type of Body with
  | context [Z.leb ?l ?r] => destruct (Z.leb l r); reduce_body Body; [discriminate|]
  end | match type of Body with
  | context [ld64 m (tier0 200) (add shape (W 4))] =>
      destruct (ld64 m (tier0 200) (add shape (W 4))) as [np2|err];
      reduce_body Body; [|discriminate]
  end;
  match type of Body with
  | context [Z.leb ?l ?r] => destruct (Z.leb l r); reduce_body Body; [discriminate|]
  end ].
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [arg|err];
      reduce_body Body; [|discriminate]
  end.
  try (match type of Body with
  | context [ld64 m (tier0 200) (add shape (W 4))] =>
      destruct (ld64 m (tier0 200) (add shape (W 4))) as [np3|err];
      reduce_body Body; [|discriminate]
  end).
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "struct_proj_guards" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "struct_proj_guards" zzArgs zzHeap) as [[guards mguards]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_lps" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_lps" zzArgs zzHeap) as [[levels mlevels]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [name|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [cName|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [param|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [wide|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_struct_proj_table" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_struct_proj_table" zzArgs zzHeap) as [[out mout]|err] eqn:Write;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  exact (metadata _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Write).
Qed.

Theorem tables fuel shape ptr n groups ng projs np v m values t :
  run AguaCheckerSourceProgram fuel "check_block_tables" [shape;ptr;n;groups;ng;projs;np;v] m = Ok (values,t) ->
  hd (W 0) values = v.
Proof.
  revert shape ptr n groups ng projs np v m values t.
  induction fuel as [|k IH]; intros shape ptr n groups ng projs np v m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_tables_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0203 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. reflexivity. }
  destruct (X64Words.eqb ng (W 0)); reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. reflexivity. }
  destruct (X64Words.eqb np (W 0)); reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. reflexivity. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ctors|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [fields|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nctor|err];
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb nctor (W 1)); reduce_body Body.
  {
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nproj|err];
        reduce_body Body; [|discriminate]
    end.
    destruct (X64Words.eqb nproj (W 1)); reduce_body Body.
    {
      match type of Body with
      | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nr|err];
          reduce_body Body; [|discriminate]
      end.
      destruct (X64Words.eqb nr (W 0)); reduce_body Body.
      {
        match type of Body with
        | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [offC|err];
            reduce_body Body; [|discriminate]
        end.
        match type of Body with
        | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [offP|err];
            reduce_body Body; [|discriminate]
        end.
        rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
        match type of Body with
        | context [run ?zzProg ?zzFuel "check_block_tables_one" ?zzArgs ?zzHeap] =>
            destruct (run zzProg zzFuel "check_block_tables_one" zzArgs zzHeap) as [[first mfirst]|err] eqn:One;
              reduce_body Body; [|discriminate]
        end.
        rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
        match type of Body with
        | context [run ?zzProg ?zzFuel "check_block_tables" ?zzArgs ?zzHeap] =>
            destruct (run zzProg zzFuel "check_block_tables" zzArgs zzHeap) as [[out mout]|err] eqn:Tail;
              reduce_body Body; [|discriminate]
        end.
        injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
        rewrite (IH _ _ _ _ _ _ _ _ _ _ _ Tail).
        exact (singleton _ _ _ _ _ _ _ _ _ One).
      }
      {
        rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
        match type of Body with
        | context [run ?zzProg ?zzFuel "check_block_tables" ?zzArgs ?zzHeap] =>
            destruct (run zzProg zzFuel "check_block_tables" zzArgs zzHeap) as [[out mout]|err] eqn:Tail;
              reduce_body Body; [|discriminate]
        end.
        injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
        rewrite (IH _ _ _ _ _ _ _ _ _ _ _ Tail).
        reflexivity.
      }
    }
    {
      rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
      match type of Body with
      | context [run ?zzProg ?zzFuel "check_block_tables" ?zzArgs ?zzHeap] =>
          destruct (run zzProg zzFuel "check_block_tables" zzArgs zzHeap) as [[out mout]|err] eqn:Tail;
            reduce_body Body; [|discriminate]
      end.
      injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
      rewrite (IH _ _ _ _ _ _ _ _ _ _ _ Tail).
      reflexivity.
    }
  }
  {
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "check_block_tables" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "check_block_tables" zzArgs zzHeap) as [[out mout]|err] eqn:Tail;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    rewrite (IH _ _ _ _ _ _ _ _ _ _ _ Tail).
    reflexivity.
  }
Qed.

End AguaLPendingBlockTables.
Print Assumptions AguaLPendingBlockTables.metadata
  AguaLPendingBlockTables.singleton
  AguaLPendingBlockTables.tables.
