(** Exact kgrowH5/H6 budget resets and the two complete marked ranges. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaRehashModel
  AguaLArenaRehashCode AguaLArenaRehashStep AguaLArenaRehashLoop.
Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaRehashModel AguaLArenaRehashCode
  AguaLArenaRehashStep AguaLArenaRehashLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashRanges.
Definition rangeHead first := Seq (Assign 3 (Var first)) (Assign 8 (Var 2)).
Definition rangeHeadState first s := setLoc (setLoc s 3 (locals s first)) 8 (locals s 2).
Definition rangeCode sa kind first upper := Seq (rangeHead first) (rehashLoop sa kind upper).
Definition rangesCode sa kind := Seq (rangeHead 18) (Seq (rehashLoop sa kind 19)
  (Seq (rangeHead 20) (rehashLoop sa kind 21))).
Definition rangeModel sa kind first upper s := rehash kind (tierA sa (locals s 0)) (locals s 1)
  (locals s 5) (locals s 14) (locals s first) (locals s upper) (locals s 2) (heap s).
Definition rangesModel kind a n2 n ob bt ranges m :=
  match rehash kind a n2 ob bt (rangeA0 ranges) (rangeA1 ranges) n m with
  | None=>None | Some (mid,_)=>
    match rehash kind a n2 ob bt (rangeB0 ranges) (rangeB1 ranges) n mid with
    | None=>None | Some (last,_)=>Some last end end.
Definition rangesAt sa kind s := rangesModel kind (tierA sa (locals s 0)) (locals s 1) (locals s 2)
  (locals s 5) (locals s 14) (rangesOf s) (heap s).
Definition RangeStart first := first=18%nat \/ first=20%nat.
Theorem range_head_run p k first s : step p k (rangeHead first) s=Ok (Normal,rangeHeadState first s).
Proof. reflexivity. Qed.
Lemma range_head_model sa kind first upper s : RangeEnd upper ->
  rehashAt sa kind upper (rangeHeadState first s)=rangeModel sa kind first upper s.
Proof. intros [E|E]; subst upper; reflexivity. Qed.
Lemma range_head_frame first s : RehashFrame s (rangeHeadState first s).
Proof.
  unfold RehashFrame; intros j H Nb X E V Q Hash J D A B C; cbn [rangeHeadState setLoc locals].
  rewrite (proj2 (Nat.eqb_neq j 8) E),(proj2 (Nat.eqb_neq j 3) H); reflexivity.
Qed.
Theorem range_code_success p fuel sa kind first upper s r t : RangeEnd upper ->
  step p (exec p fuel) (rangeCode sa kind first upper) s=Ok (r,t) ->
  r=Normal /\ rangeModel sa kind first upper s=Some (heap t,locals t 8) /\ RehashFrame s t.
Proof.
  intros End Run; cbn [rangeCode step] in Run; rewrite range_head_run in Run; cbn [bind] in Run.
  change (exec p (Datatypes.S fuel) (rehashLoop sa kind upper) (rangeHeadState first s)=Ok (r,t)) in Run.
  destruct (rehash_loop_success p (Datatypes.S fuel) sa kind upper (rangeHeadState first s) r t End Run)
    as [Signal [Model [Done Frame]]].
  split; [exact Signal|]; split.
  - rewrite range_head_model in Model by exact End; exact Model.
  - unfold RehashFrame in *; intros; rewrite Frame by assumption; apply range_head_frame; assumption.
Qed.
Lemma ranges_code_split p k sa kind s : step p k (rangesCode sa kind) s=
  step p k (Seq (rangeCode sa kind 18 19) (rangeCode sa kind 20 21)) s.
Proof.
  cbn [rangesCode rangeCode step]; rewrite range_head_run; cbn [bind].
  destruct (step p k (rehashLoop sa kind 19) (rangeHeadState 18 s)) as [[r t]|e]; [destruct r|]; reflexivity.
Qed.
Theorem ranges_code_success p fuel sa kind s r t :
  step p (exec p fuel) (rangesCode sa kind) s=Ok (r,t) ->
  r=Normal /\ rangesAt sa kind s=Some (heap t) /\ RehashFrame s t.
Proof.
  intro Run; rewrite ranges_code_split in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (rangeCode sa kind 18 19) s) as [[signal mid]|err] eqn:First;
    cbn [bind] in Run; [|discriminate].
  destruct (range_code_success p fuel sa kind 18 19 s signal mid (or_introl eq_refl) First)
    as [Signal [One Frame]]; subst signal.
  destruct (range_code_success p fuel sa kind 20 21 mid r t (or_intror eq_refl) Run)
    as [Signal [Two Last]].
  split; [exact Signal|]; split.
  - unfold rangesAt,rangesModel; cbn [rangesOf rangeA0 rangeA1 rangeB0 rangeB1].
    fold (rangeModel sa kind 18 19 s); rewrite One.
    unfold rangeModel in Two.
    rewrite (Frame 0%nat),(Frame 1%nat),(Frame 2%nat),(Frame 5%nat),(Frame 14%nat),
      (Frame 20%nat),(Frame 21%nat) in Two by discriminate.
    cbn [rangesOf rangeB0 rangeB1]; rewrite Two; reflexivity.
  - unfold RehashFrame in *; intros; rewrite Last,Frame by assumption; reflexivity.
Qed.
Print Assumptions ranges_code_success.
End AguaLArenaRehashRanges.
