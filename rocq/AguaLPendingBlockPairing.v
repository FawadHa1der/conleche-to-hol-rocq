(** Pointwise constructor lengths. num_ctors_of traverses the original
    member list without changing its heap. A pairing identifies the group
    width on each iteration, so no aggregate count is postulated. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart002 AguaCheckerSourcePart007 AguaCheckerSourcePart038 AguaLPendingBlockPush AguaLPendingBlockLengths AguaLPendingBlockPins.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockPairing.

Lemma num_ctors_of_code :
  lookup AguaCheckerSourceProgram "num_ctors_of" = Some AguaCheckerSourceFn1223.
Proof. reflexivity. Qed.
Lemma block_shape_all_ctors_code :
  lookup AguaCheckerSourceProgram "block_shape_all_ctors" = Some AguaCheckerSourceFn0092.
Proof. reflexivity. Qed.
Lemma check_sum_ctors_code :
  lookup AguaCheckerSourceProgram "check_sum_ctors" = Some AguaCheckerSourceFn0238.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Import AguaLPendingBlockPush AguaLPendingBlockPins.

Inductive Widths (m : mem) : word -> word -> list word -> Prop :=
| NilWidth ptr n : X64Words.eqb n (W 0) = true -> Widths m ptr n []
| MoreWidth ptr n row width rest :
    X64Words.eqb n (W 0) = false ->
    ld64 m (tier0 200) ptr = Ok row ->
    ld64 m (tier0 200) (add row (W 3)) = Ok width ->
    Widths m (add ptr (W 1)) (sub n (W 1)) rest ->
    Widths m ptr n (width :: rest).
Fixpoint total (widths : list word) : Z :=
  match widths with [] => 0 | x :: rest => U x + total rest end.

Lemma checked_add x y :
  (U (add x y) <? U y) = false -> U (add x y) = U x + U y.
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

Theorem members fuel ptr n m values t :
  run AguaCheckerSourceProgram fuel "num_ctors_of" [ptr;n] m = Ok (values,t) ->
  t = m /\ exists widths, Widths m ptr n widths /\ U (hd (W 0) values) = total widths.
Proof.
  revert ptr n m values t.
  induction fuel as [|k IH]; intros ptr n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ num_ctors_of_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & StateEq); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1223 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  {
    injection Body as Signal Final. subst sig last.
    apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
    subst t. rewrite Result. cbn [retVal hd tl].
    split; [reflexivity|]. exists []. split; [constructor; exact Empty|].
    cbn [total]. rewrite U_W. reflexivity. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "num_ctors_of" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "num_ctors_of" zzArgs zzHeap) as [[rest next]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err] eqn:Ptr;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [width|err] eqn:Read;
      reduce_body Body; [|discriminate]
  end.
  destruct (U (add width (hd (W 0) rest)) <? U (hd (W 0) rest)) eqn:Safe; reduce_body Body; [discriminate|].
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
  subst t. rewrite Result. cbn [retVal hd tl].
  destruct (IH _ _ _ _ _ Tail) as [Same [widths [Rows Sum]]]. subst next.
  split; [reflexivity|]. exists (width :: widths). split.
  - exact (MoreWidth m ptr n row width widths Empty Ptr Read Rows).
  - cbn [total]. rewrite (checked_add _ _ Safe), Sum. reflexivity.
Qed.

Definition MemberWidths m shape widths :=
  exists ptr n, ld64 m (tier0 200) shape = Ok ptr /\
    ld64 m (tier0 200) (add shape (W 1)) = Ok n /\
    Widths m ptr n widths.

Theorem flattened fuel shape m values t :
  run AguaCheckerSourceProgram fuel "block_shape_all_ctors" [shape] m = Ok (values,t) ->
  exists widths, MemberWidths m shape widths /\ U (hd (W 0) (tl values)) = total widths.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_all_ctors_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0092 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr|err] eqn:Members;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [n|err] eqn:Count;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "num_ctors_of" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "num_ctors_of" zzArgs zzHeap) as [[sum msum]|err] eqn:Sum;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_alloc" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_alloc" zzArgs zzHeap) as [[dest mdest]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_all_ctors_go" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_all_ctors_go" zzArgs zzHeap) as [[out mout]|err];
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  destruct (members _ _ _ _ _ _ Sum) as [_ [widths [Rows Size]]].
  exists widths. split; [|exact Size]. exists ptr, n. exact (conj Members (conj Count Rows)).
Qed.

Definition Seen fuel shape nf nr src n m widths :=
  exists k fields data, fuel = Datatypes.S k /\
    run AguaCheckerSourceProgram k "block_split" [src;n] m = Ok (fields,data) /\
    ld64 data (tier0 200) (add (hd (W 0) (tl fields)) (W 1)) = Ok nf /\
    ld64 data (tier0 200) (add (hd (W 0) (tl fields)) (W 5)) = Ok nr /\
    MemberWidths data shape widths.

Lemma original fuel shape nf nr src n m nc :
  Flatten fuel shape nf nr src n m nc ->
  exists widths, Seen fuel shape nf nr src n m widths /\ U nc = total widths.
Proof.
  intros (k & fields & data & ctors & endC & Depth & Split & _ & Nf & Nr & Run & Nc).
  destruct (flattened _ _ _ _ _ Run) as (widths & Rows & Size).
  exists widths. split; [|rewrite <- Nc; exact Size].
  exists k, fields, data. exact (conj Depth (conj Split (conj Nf (conj Nr Rows)))).
Qed.

Theorem checked_group fuel v v0 name lps nl np idx sort flag elt former rows n m values t :
  run AguaCheckerSourceProgram fuel "check_sum_ctors" [v;v0;name;lps;nl;np;idx;sort;flag;elt;former;rows;n] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = U n.
Proof.
  revert v v0 name lps nl np idx sort flag elt former rows n m values t.
  induction fuel as [|k IH]; intros v v0 name lps nl np idx sort flag elt former rows n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ check_sum_ctors_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0238 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). rewrite Zero. lia. }
  destruct (U (add np idx) <? U np); reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ci|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [field|err];
      reduce_body Body; [|discriminate]
  end.
  destruct (U (add np field) <? U np); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_sum_ctor" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_sum_ctor" zzArgs zzHeap) as [[one mone]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rec2" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rec2" zzArgs zzHeap) as [[payload mpayload]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rec2" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rec2" zzArgs zzHeap) as [[info minfo]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_sum_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_sum_ctors" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[other mother]|err];
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  rewrite (AguaLPendingBlockLengths.cons _ _ _ _ _ _ _ Cons),
    (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail), (AguaLPendingBasisWidth.pred _ Empty). lia.
Qed.


(** A shape supplies one width for each member. At every successful
    push the two loads may be compared to this list, independently of
    the resulting environment value. The tail is checked at the actual
    next heap and next view. *)
Fixpoint Matches (widths : list word) (k : nat) (params ptr n v : word) (m : mem)
    {struct widths} : Prop :=
  match widths with
  | [] => X64Words.eqb n (W 0) = true
  | width :: rest =>
    X64Words.eqb n (W 0) = false /\
    forall row cells w pushed next,
      ld64 m (tier0 200) ptr = Ok row ->
      ld64 m (tier0 200) row = Ok cells ->
      ld64 m (tier0 200) (add row (W 1)) = Ok w ->
      run AguaCheckerSourceProgram (Nat.pred k) "cons_sum_ctors" [params;cells;w;v] m =
        Ok (pushed,next) ->
      width = w /\ Matches rest (Nat.pred k) params (add ptr (W 1)) (sub n (W 1))
        (hd (W 0) pushed) next
  end.

Lemma paired k params ptr n v m pushed next count :
  Groups k params ptr n v m pushed next count ->
  forall widths, Matches widths k params ptr n v m -> total widths = count.
Proof.
  intro Sites. induction Sites as
    [k params ptr n v m Empty
    |k params ptr n v m row cells width pushed next rest final count
       Nonempty Row Cells Width Push Tail Nested IH].
  - intros [|w ws] MatchRows; [reflexivity|].
    cbn [Matches] in MatchRows. destruct MatchRows as [Other _]. congruence.
  - intros [|w ws] MatchRows.
    + cbn [Matches] in MatchRows. congruence.
    + cbn [Matches] in MatchRows.
      destruct (proj2 MatchRows row cells width pushed next Row Cells Width Push)
        as [Equal More]. subst w. cbn [total]. rewrite (IH _ More). reflexivity.
Qed.

Theorem group_width fuel shape nf nr src n m nc k params ptr ng v sorted pushed next count :
  Flatten fuel shape nf nr src n m nc ->
  Groups k params ptr ng v sorted pushed next count ->
  (forall widths, Seen fuel shape nf nr src n m widths ->
    Matches widths k params ptr ng v sorted) ->
  count = U nc.
Proof.
  intros Guard Visits Each.
  destruct (original _ _ _ _ _ _ _ _ Guard) as (widths & Data & Width).
  rewrite Width. symmetry. exact (paired _ _ _ _ _ _ _ _ _ Visits widths (Each widths Data)).
Qed.

End AguaLPendingBlockPairing.
Print Assumptions AguaLPendingBlockPairing.checked_add
  AguaLPendingBlockPairing.members
  AguaLPendingBlockPairing.flattened
  AguaLPendingBlockPairing.original
  AguaLPendingBlockPairing.checked_group AguaLPendingBlockPairing.paired
  AguaLPendingBlockPairing.group_width.
