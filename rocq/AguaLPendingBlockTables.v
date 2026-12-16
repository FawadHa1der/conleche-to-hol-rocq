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

(** Verify straight-line metadata writes without constructing the
    thirteen successive heaps. Stop statements have no successful
    outcome. All calls and either arm of every conditional must leave
    the source visibility local unchanged. *)
Local Fixpoint frame (x : nat) c :=
  match c with
  | Skip | St64 _ _ _ | Stop _ => true
  | Assign y _ => negb (Nat.eqb x y)
  | Call ys _ _ => negb (existsb (Nat.eqb x) ys)
  | Seq a b | Ite _ a b => frame x a && frame x b
  | _ => false
  end.

Local Lemma slots s xs vs x :
  existsb (Nat.eqb x) xs = false -> locals (setLocs s xs vs) x = locals s x.
Proof.
  revert s vs. induction xs as [|y ys IH]; intros s vs Clean; [reflexivity|].
  cbn [existsb] in Clean. apply orb_false_iff in Clean as [Head Tail].
  cbn [setLocs]. rewrite IH by exact Tail. cbn [setLoc locals]. rewrite Head. reflexivity.
Qed.

Local Lemma keeps p k c s sig endState x :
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


Local Fixpoint final_local (x : nat) c :=
  match c with
  | Return es =>
    match es with
    | [e] => match e with Var y => Nat.eqb x y | _ => false end
    | _ => false
    end
  | Seq a b => frame x a && final_local x b
  | _ => false
  end.

Local Lemma returns_local p k c s sig t x :
  final_local x c = true -> step p k c s = Ok (sig,t) ->
  sig = Returned [locals s x].
Proof.
  revert s.
  induction c as [|y e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IH| |es|ys name args|e
    |g e|a tier i e|d di src si n|d di src si n|y src i e classes|a tier i e];
    intros s Clean Run; cbn [final_local] in Clean; try discriminate Clean.
  - apply andb_true_iff in Clean as [Ca Cb]. cbn [step] in Run.
    destruct (step p k a s) as [[r mid]|err] eqn:First; cbn [bind] in Run; [|discriminate].
    destruct (keeps _ _ _ _ _ _ _ Ca First) as [NormalA Old]. subst r.
    rewrite (IHb mid Cb Run), Old. reflexivity.
  - destruct es as [|e [|e1 es]]; [discriminate| |discriminate].
    destruct e as [w|y|op a b|a i|a i|a|a|cmp a b|bs i|g|
      a tier i|a tier|bytes i|a tier i|a tier i high]; try discriminate.
    apply Nat.eqb_eq in Clean. subst y.
    cbn [step evalArgs evalE bind] in Run. injection Run as Signal EndState. subst sig. reflexivity.
Qed.
Local Lemma meta_code : final_local 10 (body AguaCheckerSourceFn0234) = true.
Proof. reflexivity. Qed.

Theorem metadata fuel name ctor lps nl np fields extra guards ng cv v m values t :
  run AguaCheckerSourceProgram fuel "check_struct_proj_table" [name;ctor;lps;nl;np;fields;extra;guards;ng;cv;v] m = Ok (values,t) ->
  hd (W 0) values = v.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_struct_proj_table_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body.
  pose proof (returns_local _ _ _ _ _ _ _ meta_code Body) as Signal.
  rewrite Result, Signal. reflexivity.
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
