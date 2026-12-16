(** Three copy loops differ only in the source array and recursive name.
    Keeping the destination lower bound as a separate parameter makes
    both segments of sl_append usable without assuming disjoint inputs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaCheckerSourcePart003 AguaCheckerSourcePart006
  AguaCheckerSourcePart014 AguaCheckerSourcePart027 AguaCheckerSourcePart032
  AguaCheckerSourcePart043 AguaCheckerSourcePart047.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix.
Module AguaLPendingIwWrites.

Definition copyLoop name source :=
  FunDecl 3 4
  (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip)
  (Seq (St64 200 (Var 0) (Ld64 source (Var 1)))
  (Seq (Call [3%nat] name [Binary BAdd (Var 0) (Const (W 1));
    Binary BAdd (Var 1) (Const (W 1));Binary BSub (Var 2) (Const (W 1))])
    (Return [Const (W 0)])))).

Lemma iw_loop :
  lookup AguaCheckerSourceProgram "iw_copy" = Some (copyLoop "iw_copy" 200).
Proof. exact iw_copy_code. Qed.
Lemma er_loop :
  lookup AguaCheckerSourceProgram "er_copy" = Some (copyLoop "er_copy" 136).
Proof. change (lookup AguaCheckerSourceProgram "er_copy" = Some AguaCheckerSourceFn0460).
  reflexivity. Qed.
Lemma spn_loop :
  lookup AguaCheckerSourceProgram "spn_to_iw" = Some (copyLoop "spn_to_iw" 144).
Proof. change (lookup AguaCheckerSourceProgram "spn_to_iw" = Some AguaCheckerSourceFn1534).
  reflexivity. Qed.
Lemma er_code :
  lookup AguaCheckerSourceProgram "er_to_iw" = Some AguaCheckerSourceFn0467.
Proof. reflexivity. Qed.
Lemma snoc_code :
  lookup AguaCheckerSourceProgram "sl_snoc" = Some AguaCheckerSourceFn1519.
Proof. reflexivity. Qed.
Lemma append_code :
  lookup AguaCheckerSourceProgram "sl_append" = Some AguaCheckerSourceFn1508.
Proof. reflexivity. Qed.

(** The record instances use the freshly returned address for field zero,
    and the same local plus a literal offset for each later word. *)
Fixpoint fields (base : nat) (slots : list nat) :=
  match slots with
  | [] => Return [Var base]
  | i::rest =>
      Seq (St64 200 (Binary BAdd (Var base) (Const (W (Z.of_nat i)))) (Var i))
          (fields base rest)
  end.
Definition recordDecl (width : nat) (slots : list nat) :=
  FunDecl width (Datatypes.S width)
    (Seq (Call [width] "iw_alloc" [Const (W (Z.of_nat width))])
     (Seq (St64 200 (Var width) (Var 0)) (fields width slots))).

Lemma record2 :
  lookup AguaCheckerSourceProgram "rec2" = Some (recordDecl 2 (seq 1 1)).
Proof. change (lookup AguaCheckerSourceProgram "rec2" = Some AguaCheckerSourceFn1388).
  reflexivity. Qed.
Lemma record3 :
  lookup AguaCheckerSourceProgram "rec3" = Some (recordDecl 3 (seq 1 2)).
Proof. change (lookup AguaCheckerSourceProgram "rec3" = Some AguaCheckerSourceFn1389).
  reflexivity. Qed.
Lemma record4 :
  lookup AguaCheckerSourceProgram "rec4" = Some (recordDecl 4 (seq 1 3)).
Proof. change (lookup AguaCheckerSourceProgram "rec4" = Some AguaCheckerSourceFn1390).
  reflexivity. Qed.
Lemma record5 :
  lookup AguaCheckerSourceProgram "rec5" = Some (recordDecl 5 (seq 1 4)).
Proof. change (lookup AguaCheckerSourceProgram "rec5" = Some AguaCheckerSourceFn1391).
  reflexivity. Qed.
Lemma record6 :
  lookup AguaCheckerSourceProgram "rec6" = Some (recordDecl 6 (seq 1 5)).
Proof. change (lookup AguaCheckerSourceProgram "rec6" = Some AguaCheckerSourceFn1392).
  reflexivity. Qed.
Lemma record9 :
  lookup AguaCheckerSourceProgram "block_shape_pack" = Some (recordDecl 9 (seq 1 8)).
Proof. change (lookup AguaCheckerSourceProgram "block_shape_pack" = Some AguaCheckerSourceFn0107).
  reflexivity. Qed.
Lemma record13 :
  lookup AguaCheckerSourceProgram "mk_target_major" = Some (recordDecl 13 (seq 1 12)).
Proof. change (lookup AguaCheckerSourceProgram "mk_target_major" = Some AguaCheckerSourceFn1044).
  reflexivity. Qed.
Lemma record19 :
  lookup AguaCheckerSourceProgram "check_block_pass_rec" = Some (recordDecl 19 (seq 1 18)).
Proof. change (lookup AguaCheckerSourceProgram "check_block_pass_rec" = Some AguaCheckerSourceFn0197).
  reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma record_fields p k width slots s sig last :
  Forall (fun i => (i < width)%nat) slots ->
  U (locals s width) + Z.of_nat width < wordModulus ->
  step p k (fields width slots) s = Ok (sig,last) ->
  sig = Returned [locals s width] /\
  top (heap last) = top (heap s) /\
  forall q, U q < U (locals s width) -> cell (heap last) q = cell (heap s) q.
Proof.
  revert s. induction slots as [|i tail IH]; intros s Bound Safe Run.
  - cbn [fields step evalArgs evalE bind] in Run.
    injection Run as Signal Last. subst sig last. repeat split; intros; reflexivity.
  - inversion Bound as [|j js Index Rest]. subst.
    cbn [fields step evalE evalBin bind] in Run.
    destruct (bound (add (locals s width) (W (Z.of_nat i))) (words (heap s) (tier0 200)));
      cbn [bind] in Run; [|discriminate].
    destruct (IH (setHeap s (set64 (heap s) (tier0 200)
        (add (locals s width) (W (Z.of_nat i))) (locals s i))) Rest Safe Run)
      as (Signal & End & Kept).
    cbn [locals heap setHeap] in Signal, End, Kept.
    rewrite write_top in End. split; [exact Signal|]. split; [exact End|].
    intros q Old. rewrite (Kept _ Old). unfold cell.
    apply read_word_set64_index. intro Equal. rewrite <- Equal,offset in Old by lia. lia.
Qed.

Local Opaque fields.
Theorem record_frame name width k args m values t :
  lookup AguaCheckerSourceProgram name = Some (recordDecl width (seq 1 (width-1))) ->
  (0 < width)%nat -> Z.of_nat width < wordModulus ->
  run AguaCheckerSourceProgram k name args m = Ok (values,t) ->
  Grows m t /\ U (hd (W 0) values) = top m /\
  top t = top m + Z.of_nat width /\ top t < wordModulus.
Proof.
  intros Lookup Positive Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [recordDecl body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [W (Z.of_nat width)] m)
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  rewrite U_W,Z.mod_small in Safe,Bump by lia.
  assert (Room : U (hd (W 0) ptr) + Z.of_nat width < wordModulus) by lia.
  rewrite Nat.eqb_refl in Body. reduce_body Body.
  destruct (bound (hd (W 0) ptr) (words next (tier0 200)));
    reduce_body Body; [|discriminate].
  assert (Indices : Forall (fun i => (i < width)%nat) (seq 1 (width-1))).
  { apply Forall_forall. intros i H. apply in_seq in H. lia. }
  match type of Body with
  | step ?p ?e (fields _ _) ?mid = _ =>
      assert (At : locals mid width = hd (W 0) ptr) by
        (cbn [locals setHeap setLoc]; try rewrite Nat.eqb_refl; reflexivity);
      destruct (record_fields p e width _ mid sig last Indices
        ltac:(rewrite At; exact Room) Body) as (Signal & End & Kept);
      rewrite At in Signal,Kept
  end.
  cbn [heap setHeap setLoc] in End,Kept. rewrite write_top in End.
  apply (f_equal heap) in Final. cbn [heap] in Final.
  subst sig t. rewrite Result. cbn [retVal hd].
  split; [|split; [exact Base|split; lia]].
  split; [lia|]. intros q Old. rewrite (Kept q ltac:(lia)).
  rewrite <- (proj2 Grow q Old). unfold cell.
  apply read_word_set64_index. intro Equal. rewrite Equal in Base. lia.
Qed.

Lemma copied name source k limit d src n m ws t :
  lookup AguaCheckerSourceProgram name = Some (copyLoop name source) ->
  run AguaCheckerSourceProgram k name [d;src;n] m = Ok (ws,t) ->
  limit <= top m -> limit <= U d -> U d + U n < wordModulus -> Preserved limit m t.
Proof.
  intro Lookup. revert d src n m ws t.
  induction k as [|k IH]; intros d src n m ws t Run Old First Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [copyLoop body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    split; [exact Old|intros; reflexivity].
  - destruct (ld64 m (tier0 source) src) as [v|err]; reduce_body Body; [|discriminate].
    destruct (bound d (words m (tier0 200))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run AguaCheckerSourceProgram k name
      [add d (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 200) d v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
    pose proof (U_range (sub n (W 1))).
    assert (Inc : U (add d (W 1)) = U d + 1) by (apply offset; lia).
    eapply join; [exact (store limit m d v Old First)|].
    exact (IH _ _ _ _ _ _ Tail ltac:(rewrite write_top; exact Old) ltac:(lia) ltac:(lia)).
Qed.

Theorem cons k x xs n m ws t :
  run AguaCheckerSourceProgram k "sl_cons" [x;xs;n] m = Ok (ws,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_cons_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1509 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add n (W 1)) (W 0)) eqn:Guard; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [add n (W 1)] m)
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (bound (hd (W 0) ptr) (words next (tier0 200))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "iw_copy" ?args ?start] =>
      destruct (run p fuel "iw_copy" args start) as [[rs after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  rewrite (AguaLPendingEnvPush.no_wrap _ Guard) in Safe,Bump.
  pose proof (U_range n).
  assert (Inc : U (add (hd (W 0) ptr) (W 1)) = top m + 1).
  { rewrite offset by lia. lia. }
  eapply join; [exact Grow|].
  eapply join; [exact (store (top m) next (hd (W 0) ptr) x (proj1 Grow) ltac:(lia))|].
  eapply (copied _ _ _ _ _ _ _ _ _ _ iw_loop Copy); [rewrite write_top| |]; lia.
Qed.

Theorem snoc k xs n x m ws t :
  run AguaCheckerSourceProgram k "sl_snoc" [xs;n;x] m = Ok (ws,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ snoc_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1519 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add n (W 1)) (W 0)) eqn:Guard; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [add n (W 1)] m)
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_copy" [hd (W 0) ptr;xs;n] next)
    as [[rs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
  destruct (bound (add (hd (W 0) ptr) n) (words after (tier0 200)));
    reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  rewrite (AguaLPendingEnvPush.no_wrap _ Guard) in Safe,Bump.
  pose proof (U_range n). pose proof (U_range (hd (W 0) ptr)).
  pose proof (copied _ _ _ (top m) _ _ _ _ _ _ iw_loop Copy (proj1 Grow)
    ltac:(lia) ltac:(lia)) as Kept.
  eapply join; [exact Grow|]. eapply join; [exact Kept|].
  apply store; [exact (proj1 Kept)|]. rewrite add_unsigned, Z.mod_small by lia. lia.
Qed.

Lemma sum x y :
  (U (add x y) <? U x) = false -> U (add x y) = U x + U y.
Proof.
  intro Safe. apply Z.ltb_ge in Safe.
  rewrite add_unsigned in Safe |- *.
  pose proof (U_range x). pose proof (U_range y).
  destruct (Z_lt_ge_dec (U x + U y) wordModulus) as [Fit|Over].
  - apply Z.mod_small. lia.
  - assert (Red : (U x + U y) mod wordModulus =
        (U x + U y - wordModulus) mod wordModulus).
    { rewrite Zminus_mod, Z.mod_same, Z.sub_0_r, Z.mod_mod by (unfold wordModulus; lia).
      reflexivity. }
    rewrite Red, Z.mod_small in Safe by lia. lia.
Qed.

Theorem append k xs nx ys ny m ws t :
  run AguaCheckerSourceProgram k "sl_append" [xs;nx;ys;ny] m = Ok (ws,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ append_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1508 body] in Body. reduce_body Body.
  destruct (U (add nx ny) <? U nx) eqn:Guard; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [add nx ny] m)
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_copy" [hd (W 0) ptr;xs;nx] next)
    as [[lefts mid]|err] eqn:First; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_copy" [add (hd (W 0) ptr) nx;ys;ny] mid)
    as [[rights after]|err] eqn:Last; reduce_body Body; [|discriminate].
  injection Body as Signal End. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  rewrite (sum _ _ Guard) in Safe,Bump.
  pose proof (U_range nx). pose proof (U_range ny). pose proof (U_range (hd (W 0) ptr)).
  assert (Second : U (add (hd (W 0) ptr) nx) = top m + U nx).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (copied _ _ _ (top m) _ _ _ _ _ _ iw_loop First (proj1 Grow)
    ltac:(lia) ltac:(lia)) as Kept.
  eapply join; [exact Grow|]. eapply join; [exact Kept|].
  exact (copied _ _ _ (top m) _ _ _ _ _ _ iw_loop Last (proj1 Kept)
    ltac:(lia) ltac:(lia)).
Qed.

Theorem from_er k src n m ws t :
  run AguaCheckerSourceProgram k "er_to_iw" [src;n] m = Ok (ws,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ er_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0467 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [n] m)
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "er_copy" [hd (W 0) ptr;src;n] next)
    as [[rs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  eapply join; [exact Grow|].
  exact (copied _ _ _ (top m) _ _ _ _ _ _ er_loop Copy (proj1 Grow)
    ltac:(lia) ltac:(lia)).
Qed.

End AguaLPendingIwWrites.
Print Assumptions AguaLPendingIwWrites.record_frame AguaLPendingIwWrites.copied
  AguaLPendingIwWrites.cons AguaLPendingIwWrites.snoc AguaLPendingIwWrites.append
  AguaLPendingIwWrites.from_er.
