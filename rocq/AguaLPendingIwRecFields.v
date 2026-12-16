(** One-word outputs in the two allocation branches of generation.
    The successful recursive field traversal may also allocate lists in
    the enclosing frame. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecCalls AguaLPendingIwRecPlan AguaLPendingIwDrivers
  AguaLPendingBlockPrepare
  AguaCheckerSourcePart008 AguaCheckerSourcePart014.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls.
Module AguaLPendingIwRecFields.

Lemma erase_fvar_tys_code :
  lookup AguaCheckerSourceProgram "erase_fvar_tys" = Some AguaCheckerSourceFn0469.
Proof. reflexivity. Qed.
Lemma class_fields_of_go_code :
  lookup AguaCheckerSourceProgram "class_fields_of_go" = Some AguaCheckerSourceFn0260.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma initialized k m ptr next x :
  run AguaCheckerSourceProgram k "iw_alloc" [W 1] m = Ok (ptr,next) ->
  Grows m (set64 next (tier0 200) (hd (W 0) ptr) x).
Proof.
  intro Run. destruct (allocated _ _ _ _ _ Run) as (Grow & Start & _).
  exact (join _ _ _ _ Grow (store (top m) next (hd (W 0) ptr) x (proj1 Grow) ltac:(lia))).
Qed.

Theorem erase fuel x m vs t :
  run AguaCheckerSourceProgram fuel "erase_fvar_tys" [x] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ erase_fvar_tys_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0469 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr next]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (hd (W 0) ptr) (words next (tier0 200))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "replace_fvars" ?ps ?heap0] =>
      destruct (run prog fk "replace_fvars" ps heap0) as [[out after]|err] eqn:Replace;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  exact (chain _ _ _ (initialized _ _ _ _ (W 2) Alloc)
    (AguaLPendingIwDrivers.checked_call _ _ _ _ _ _ Replace eq_refl)).
Qed.

Definition hit :=
   (Seq (Call [14%nat] "iw_alloc" [(Const (W 1))]) (St64 200%nat (Var 14%nat) (Const (W 0)))).
Definition alternative :=
   (Ite (CAnd (Compare AguaL.Ne (Var 8%nat) (Const (W 0))) (Compare AguaL.Eq (Var 9%nat) (Const (W 1)))) (Seq (Call [11%nat;12%nat;13%nat] "pi_binders" [(Const (W 4000000000));(Var 7%nat)]) (Call [14%nat] "rec3" [(Const (W 1));(Var 10%nat);(Var 12%nat)])) (Stop (Const (W 261)))).
Definition choose := (Ite (CAnd (Compare AguaL.Eq (Var 8%nat) (Const (W 0))) (Compare AguaL.Eq (Var 9%nat) (Const (W 0)))) hit alternative).
Lemma field_body : body AguaCheckerSourceFn0260 =
  (Seq (Ite (Compare AguaL.Eq (Var 6%nat) (Const (W 0))) (Return [(Const (W 0));(Const (W 0))]) Skip) (Seq (Call [7%nat] "fvar_type_d" [(Ld64 200%nat (Var 5%nat))]) (Seq (Call [8%nat] "nest_occ" [(Var 0%nat);(Var 1%nat);(Const (W 0));(Const (W 0));(Var 7%nat)]) (Seq (Call [9%nat;10%nat] "class_fields_of_hits" [(Var 2%nat);(Var 3%nat);(Var 4%nat)]) (Seq choose (Seq (Call [15%nat;16%nat] "class_fields_of_go" [(Var 0%nat);(Var 1%nat);(Var 2%nat);(Var 3%nat);(Binary BAdd (Var 4%nat) (Const (W 1)));(Binary BAdd (Var 5%nat) (Const (W 1)));(Binary BSub (Var 6%nat) (Const (W 1)))]) (Seq (Call [17%nat;18%nat] "sl_cons" [(Var 14%nat);(Var 15%nat);(Var 16%nat)]) (Return [(Var 17%nat);(Var 18%nat)])))))))).
Proof. reflexivity. Qed.

Lemma choice k s sig t :
  Ready (Datatypes.S k) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) choose s = Ok (sig,t) ->
  Grows (heap s) (heap t).
Proof.
  intros Ready0 Body. unfold choose in Body. cbn [step] in Body.
  destruct (bind_ok Body) as [test [_ Branch]]. destruct test.
  - change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) hit s =
      Ok (sig,t)) in Branch. unfold hit in Branch. reduce_body Branch.
    rewrite invoke_from_run in Branch.
    destruct (run AguaCheckerSourceProgram k "iw_alloc" [W 1] (heap s))
      as [[ptr next]|err] eqn:Alloc; reduce_body Branch; [|discriminate].
    destruct (bound (hd (W 0) ptr) (words next (tier0 200))); reduce_body Branch; [|discriminate].
    injection Branch as Signal Last. subst t. exact (initialized _ _ _ _ (W 0) Alloc).
  - exact (step_sound allowed k Ready0 alternative _ _ _ eq_refl Branch).
Qed.

Lemma choose_frame : AguaLPendingBlockPrepare.frame 0 choose = true.
Proof. reflexivity. Qed.

Local Opaque choose.
Theorem fields fuel a b c d e f g m vs t :
  Ready fuel ->
  run AguaCheckerSourceProgram fuel "class_fields_of_go" [a;b;c;d;e;f;g] m = Ok (vs,t) ->
  Grows m t.
Proof.
  intros Ready0 Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_fields_of_go_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,field_body in Body. reduce_body Body.
  destruct (X64Words.eqb g (W 0)); reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t. apply refl. }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [arg|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "fvar_type_d" ?ps ?heap0] =>
      destruct (run prog fk "fvar_type_d" ps heap0) as [[types first]|err] eqn:Types;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_occ" ?ps ?heap0] =>
      destruct (run prog fk "nest_occ" ps heap0) as [[occ second]|err] eqn:Occurrence;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "class_fields_of_hits" ?ps ?heap0] =>
      destruct (run prog fk "class_fields_of_hits" ps heap0) as [[hits third]|err] eqn:Hits;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [step ?p ?e choose ?u] =>
      destruct (step p e choose u) as [[flag mid]|err] eqn:Branch;
        cbn [bind] in Body; [|discriminate];
      pose proof (choice k u flag mid Ready0 Branch) as Chosen
  end.
  cbn [heap setLoc setHeap] in Chosen.
  destruct (AguaLPendingBlockPrepare.keeps _ _ _ _ _ _ _ choose_frame Branch) as [Done _].
  subst flag. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "class_fields_of_go" ?ps ?heap0] =>
      destruct (run prog fk "class_fields_of_go" ps heap0) as [[tail fourth]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "sl_cons" ?ps ?heap0] =>
      destruct (run prog fk "sl_cons" ps heap0) as [[out after]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  exact (chain _ _ _ (quiet_run "fvar_type_d" _ _ _ _ _ eq_refl Types)
    (chain _ _ _ (quiet_run "nest_occ" _ _ _ _ _ eq_refl Occurrence)
      (chain _ _ _ (quiet_run "class_fields_of_hits" _ _ _ _ _ eq_refl Hits)
        (chain _ _ _ Chosen
          (chain _ _ _ (use_call _ k _ _ _ _ _ Ready0 ltac:(lia) Tail eq_refl)
                       (AguaLPendingIwDrivers.checked_call _ _ _ _ _ _ Cons eq_refl)))))).
Qed.

End AguaLPendingIwRecFields.
Print Assumptions AguaLPendingIwRecFields.erase
  AguaLPendingIwRecFields.choice
  AguaLPendingIwRecFields.fields.
