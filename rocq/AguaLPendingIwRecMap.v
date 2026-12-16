(** Map-style loops initialize a fresh vector. Constructors call
    recursively through the source graph before writing the next slot.
    The code check excludes rebinding the destination, index and count. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls
  AguaLPendingBlockPrepare
  AguaCheckerSourcePart007 AguaCheckerSourcePart010 AguaCheckerSourcePart018.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingBlockPrepare.
Module AguaLPendingIwRecMap.

Lemma gen_rec_check_former_tys_code :
  lookup AguaCheckerSourceProgram "gen_rec_check_former_tys" = Some AguaCheckerSourceFn0605.
Proof. reflexivity. Qed.
Lemma gen_rec_check_former_tys_c_code :
  lookup AguaCheckerSourceProgram "gen_rec_check_former_tys_c" = Some AguaCheckerSourceFn0606.
Proof. reflexivity. Qed.
Lemma class_ctors_of_code :
  lookup AguaCheckerSourceProgram "class_ctors_of" = Some AguaCheckerSourceFn0254.
Proof. reflexivity. Qed.
Lemma classes_ctors_code :
  lookup AguaCheckerSourceProgram "classes_ctors" = Some AguaCheckerSourceFn0341.
Proof. reflexivity. Qed.

Definition vectorLoop (n d i : nat) pre value :=
  While (Compare AguaL.Ult (Var i) (Var n))
    (append_code pre (Seq (St64 200 (Binary BAdd (Var d) (Var i)) value)
      (Assign i (Binary BAdd (Var i) (Const (W 1)))))).
Definition vectorBody n d i pre value :=
  Seq (Call [d] "iw_alloc" [Var n])
  (Seq (Assign i (Const (W 0)))
  (Seq (vectorLoop n d i pre value) (Return [Var d;Var n]))).

Definition valid n d i pre :=
  negb (Nat.eqb d n) && negb (Nat.eqb i n) && negb (Nat.eqb i d) &&
  frame 0 (append_code pre Skip) && frame n (append_code pre Skip) &&
  frame d (append_code pre Skip) && frame i (append_code pre Skip) &&
  fits allowed (append_code pre Skip).

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma vector_loop k limit n d i pre value s sig t :
  valid n d i pre = true -> Ready (Datatypes.S k) ->
  limit <= top (heap s) -> limit <= U (locals s d) ->
  U (locals s d) + U (locals s n) < wordModulus ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (vectorLoop n d i pre value) s = Ok (sig,t) ->
  Preserved limit (heap s) (heap t).
Proof.
  intro Valid. pose proof Valid as Tests. unfold valid in Tests.
  apply andb_true_iff in Tests as [Tests Fits].
  apply andb_true_iff in Tests as [Tests Index].
  apply andb_true_iff in Tests as [Tests Dest].
  apply andb_true_iff in Tests as [Tests Count].
  apply andb_true_iff in Tests as [Tests Free].
  apply andb_true_iff in Tests as [Tests Id].
  apply andb_true_iff in Tests as [_ Inq].
  apply negb_true_iff in Id,Inq. apply Nat.eqb_neq in Id,Inq.
  revert s. induction k as [|k IH]; intros s Ready0 Old Start Room Body.
  all: unfold vectorLoop in Body; cbn [step evalC evalE evalCmp bind] in Body.
  all: destruct (U (locals s i) <? U (locals s n)) eqn:Inside; cbn [bind] in Body.
  2,4: injection Body as Signal Last; subst t; exact (weaken _ _ _ Old (refl _)).
  all: destruct (bind_ok Body) as [[flag next] [Run Rest]].
  all: destruct (separate_body _ _ pre _ _ _ _ Free Run) as (mid & First & Write).
  all: cbn [step evalE evalBin bind] in Write.
  all: destruct (evalE value mid) as [x|err]; cbn [bind] in Write; [|discriminate].
  all: destruct (bound (add (locals mid d) (locals mid i)) (words (heap mid) (tier0 200)));
    cbn [bind step evalE evalBin] in Write; [|discriminate].
  all: injection Write as Signal Last; subst flag next; cbn [bind] in Rest.
  - rewrite exec_zero in Rest. discriminate.
  - rewrite exec_unroll in Rest. apply Z.ltb_lt in Inside.
    pose proof (proj2 (keeps _ _ _ _ _ _ _ Dest First)) as SameD.
    pose proof (proj2 (keeps _ _ _ _ _ _ _ Count First)) as SameN.
    pose proof (proj2 (keeps _ _ _ _ _ _ _ Index First)) as SameI.
    pose proof (weaken _ _ _ Old (step_sound allowed (Datatypes.S k) Ready0
      _ _ _ _ Fits First)) as Prefix.
    pose proof (store limit (heap mid) (add (locals mid d) (locals mid i)) x (proj1 Prefix)
      ltac:(rewrite SameD,SameI; exact (address _ _ _ _ Start Room Inside))) as Stored.
    match type of Rest with
    | step _ _ _ ?u = _ =>
        assert (D : locals u d = locals s d) by
          (rewrite setLoc_out by congruence; exact SameD);
        assert (N : locals u n = locals s n) by
          (rewrite setLoc_out by congruence; exact SameN);
        pose proof (IH u (earlier _ Ready0) (proj1 Stored)
          ltac:(rewrite D; exact Start) ltac:(rewrite D,N; exact Room) Rest) as Kept
    end.
    exact (join _ _ _ _ Prefix (join _ _ _ _ Stored Kept)).
Qed.

Local Opaque vectorLoop.
Lemma vector fuel name fd n d i pre value args m vs t :
  lookup AguaCheckerSourceProgram name = Some fd ->
  body fd = vectorBody n d i pre value ->
  valid n d i pre = true -> Ready fuel ->
  run AguaCheckerSourceProgram fuel name args m = Ok (vs,t) ->
  Grows m t.
Proof.
  intros Lookup Code Valid Ready0 Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,Code in Body. unfold vectorBody in Body. cbn [step evalArgs evalE bind heap locals] in Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [localsInit args n] m)
    as [[ptr mid]|err] eqn:Alloc; cbn [bind step evalE setLocs hd tl] in Body; [|discriminate].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  pose proof Valid as Tests. unfold valid in Tests.
  do 5 (apply andb_true_iff in Tests as [Tests _]).
  apply andb_true_iff in Tests as [Tests Id].
  apply andb_true_iff in Tests as [Dn Inq].
  apply negb_true_iff in Id,Dn,Inq. apply Nat.eqb_neq in Id,Dn,Inq.
  match type of Body with
  | context [step ?p ?e (vectorLoop _ _ _ _ _) ?start] =>
      destruct (step p e (vectorLoop n d i pre value) start)
        as [[flag finish]|err] eqn:Walk; cbn [bind] in Body; [|discriminate];
      assert (Dest : locals start d = hd (W 0) ptr) by
        (rewrite setLoc_out by congruence; apply setLoc_here);
      assert (Count : locals start n = localsInit args n) by
        (rewrite !setLoc_out by congruence; reflexivity);
      pose proof (vector_loop k (top m) n d i pre value start flag finish Valid Ready0
        (proj1 Grow) ltac:(rewrite Dest,Base; lia)
        ltac:(rewrite Dest,Count,Base; exact Safe) Walk) as Kept
  end.
  destruct flag; reduce_body Body; injection Body as Signal Last; subst last;
    apply (f_equal heap) in Final; cbn [heap] in Final; subst t;
    exact (join _ _ _ _ Grow Kept).
Qed.

Local Transparent vectorLoop.
Definition pre_formers : list stmt :=
  [].
Theorem formers fuel args m vs t :
  Ready fuel -> run AguaCheckerSourceProgram fuel "gen_rec_check_former_tys" args m = Ok (vs,t) -> Grows m t.
Proof.
  exact (vector fuel _ _ 1 2 3 pre_formers (Ld64 136%nat (Binary BAdd (Ld64 200%nat (Binary BAdd (Var 0%nat) (Var 3%nat))) (Const (W 3))))
    args m vs t gen_rec_check_former_tys_code eq_refl eq_refl).
Qed.

Definition pre_specialized : list stmt :=
  [(Call [7%nat] "class_former_ty" [(Var 0%nat);(Var 1%nat);(Var 2%nat);(Ld64 200%nat (Binary BAdd (Var 3%nat) (Var 6%nat)))])].
Theorem specialized fuel args m vs t :
  Ready fuel -> run AguaCheckerSourceProgram fuel "gen_rec_check_former_tys_c" args m = Ok (vs,t) -> Grows m t.
Proof.
  exact (vector fuel _ _ 4 5 6 pre_specialized (Var 7%nat)
    args m vs t gen_rec_check_former_tys_c_code eq_refl eq_refl).
Qed.

Definition pre_group : list stmt :=
  [(Call [12%nat] "class_ctor_of" [(Var 0%nat);(Var 1%nat);(Var 2%nat);(Var 3%nat);(Var 4%nat);(Var 5%nat);(Var 6%nat);(Var 7%nat);(Ld64 200%nat (Binary BAdd (Var 8%nat) (Var 11%nat)))])].
Theorem group fuel args m vs t :
  Ready fuel -> run AguaCheckerSourceProgram fuel "class_ctors_of" args m = Ok (vs,t) -> Grows m t.
Proof.
  exact (vector fuel _ _ 9 10 11 pre_group (Var 12%nat)
    args m vs t class_ctors_of_code eq_refl eq_refl).
Qed.

Definition pre_groups : list stmt :=
  [(Assign 9%nat (Ld64 200%nat (Binary BAdd (Var 5%nat) (Var 8%nat))));
    (Call [10%nat;11%nat] "class_ctors_of" [(Var 0%nat);(Var 1%nat);(Var 2%nat);(Var 3%nat);(Var 4%nat);(Var 5%nat);(Var 6%nat);(Var 8%nat);(Ld64 200%nat (Binary BAdd (Var 9%nat) (Const (W 6))));(Ld64 200%nat (Binary BAdd (Var 9%nat) (Const (W 7))))]);
    (Call [12%nat] "rec2" [(Var 10%nat);(Var 11%nat)])].
Theorem groups fuel args m vs t :
  Ready fuel -> run AguaCheckerSourceProgram fuel "classes_ctors" args m = Ok (vs,t) -> Grows m t.
Proof.
  exact (vector fuel _ _ 6 7 8 pre_groups (Var 12%nat)
    args m vs t classes_ctors_code eq_refl eq_refl).
Qed.


End AguaLPendingIwRecMap.
Print Assumptions AguaLPendingIwRecMap.vector_loop
  AguaLPendingIwRecMap.vector
  AguaLPendingIwRecMap.formers
  AguaLPendingIwRecMap.specialized
  AguaLPendingIwRecMap.group
  AguaLPendingIwRecMap.groups.
