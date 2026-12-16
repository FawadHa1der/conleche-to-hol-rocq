(** The successful arm of basis_pin_hit selects one of the four
    non-quotient raw ROM blocks. The count test precedes both the name
    scan and the canonical comparison. Neither comparison is assumed to
    succeed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram AguaCheckerSourcePart001
  AguaLPendingBasisCount AguaLPendingBasisWidth AguaLPendingSourceWidth.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLPendingBasisCount AguaLPendingSourceWidth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBasisPin.

Definition unequal :=
  Compare AguaL.Ne
    (Ld64 136 (Binary BAdd (Ld64 200 (Binary BAdd (Var 3) (Var 5))) (Const (W 1))))
    (Ld64 136 (Binary BAdd (Ld64 136 (Binary BAdd (Var 0) (Var 5))) (Const (W 1)))).
Definition scanBody :=
  Seq (Ite unequal Break Skip)
    (Assign 5 (Binary BAdd (Var 5) (Const (W 1)))).
Definition scan := While (Compare AguaL.Ult (Var 5) (Var 4)) scanBody.
Definition miss := Return [Const (W 0);Const (W 0)].
Definition compareRows :=
  Seq (Call [7%nat;8%nat] "er_to_iw" [Var 0;Var 1])
  (Seq (Call [6%nat] "canon_eq_list" [Var 7;Var 8;Var 3;Var 4])
  (Seq (Ite (Compare AguaL.Ne (Var 6) (Const (W 0)))
    (Return [Const (W 1);Var 2]) Skip) miss)).
Definition names :=
  Seq (Assign 5 (Const (W 0)))
  (Seq scan (Ite (Compare AguaL.Eq (Var 5) (Var 4)) compareRows Skip)).
Definition trial :=
  Seq (Call [3%nat;4%nat] "rom_basis_decls" [Var 2])
  (Seq (Ite (Compare AguaL.Eq (Var 4) (Var 1)) names Skip)
       (Assign 2 (Binary BAdd (Var 2) (Const (W 1))))).
Definition search := While (Compare AguaL.Ult (Var 2) (Const (W 4))) trial.
Definition pinBody := Seq (Assign 2 (Const (W 0))) (Seq search miss).

Lemma pin_code :
  lookup AguaCheckerSourceProgram "basis_pin_hit" = Some (FunDecl 2 9 pinBody).
Proof.
  change (lookup AguaCheckerSourceProgram "basis_pin_hit" = Some AguaCheckerSourceFn0052).
  reflexivity.
Qed.

Definition Chosen n vs :=
  X64Words.eqb (hd (W 0) vs) (W 0) = false ->
  exists kind, hd (W 0) (tl vs) = code kind /\
    U n = Z.of_nat (basis_width kind) /\ kind <> BasisQuot.

Lemma bad n : Chosen n [W 0;W 0].
Proof. intro T. cbn [hd] in T. rewrite X64Words.eqb_refl in T. discriminate. Qed.

Lemma kind_of x : (U x <? U (W 4)) = true ->
  exists kind, x = code kind /\ kind <> BasisQuot.
Proof.
  intro Test. apply Z.ltb_lt in Test.
  assert (Four : U (W 4) = 4) by reflexivity. rewrite Four in Test.
  pose proof (U_range x) as Range.
  assert (Cases : U x = 0 \/ U x = 1 \/ U x = 2 \/ U x = 3) by lia.
  destruct Cases as [Zero|[One|[Two|Three]]].
  - exists BasisEq. split; [rewrite <- (W_U x), Zero; reflexivity|discriminate].
  - exists BasisNat. split; [rewrite <- (W_U x), One; reflexivity|discriminate].
  - exists BasisEmpty. split; [rewrite <- (W_U x), Two; reflexivity|discriminate].
  - exists BasisFalse. split; [rewrite <- (W_U x), Three; reflexivity|discriminate].
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add X64Words.eqb ld64 code unequal.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma scan_frame k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) scan s = Ok (sig,t) ->
  sig = Normal /\ heap t = heap s /\ locals t 1%nat = locals s 1%nat /\
  locals t 2%nat = locals s 2%nat.
Proof.
  revert s. induction k as [|k IH]; intros s Run.
  all: unfold scan, scanBody in Run; reduce_body Run.
  all: destruct (U (locals s 5%nat) <? U (locals s 4%nat)); reduce_body Run;
    [|injection Run as Signal Final; subst sig t; repeat split; reflexivity].
  all: destruct (evalC unequal s) as [[|]|err]; reduce_body Run;
    [injection Run as Signal Final; subst sig t; repeat split; reflexivity| |discriminate].
  - rewrite exec_zero in Run. discriminate.
  - rewrite exec_unroll in Run.
    exact (IH (setLoc s 5 (add (locals s 5%nat) (W 1))) Run).
Qed.

Local Opaque scan.
Definition Outcome s sig t :=
  match sig with
  | Normal => ROM (heap t) /\ locals t 1%nat = locals s 1%nat
  | Broke => False
  | Returned vs => Chosen (locals s 1%nat) vs
  end.

Lemma iteration k s sig t :
  ROM (heap s) -> (U (locals s 2%nat) <? U (W 4)) = true ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) trial s = Ok (sig,t) ->
  Outcome s sig t.
Proof.
  intros Pins Inside Run. unfold trial in Run. reduce_body Run.
  rewrite invoke_from_run in Run.
  destruct (run AguaCheckerSourceProgram k "rom_basis_decls" [locals s 2%nat] (heap s))
    as [[data m]|err] eqn:Read; reduce_body Run; [|discriminate].
  pose proof (retained _ _ _ _ _ _ Pins Read) as Current.
  destruct (X64Words.eqb (hd (W 0) (tl data)) (locals s 1%nat)) eqn:Equal;
    reduce_body Run.
  2: { injection Run as Signal Final. subst sig t. exact (conj Current eq_refl). }
  destruct (kind_of _ Inside) as (kind & Code & Other).
  rewrite Code in Read. apply X64Words.eqb_spec in Equal.
  pose proof (raw_count _ _ _ _ _ Pins Read) as Count.
  assert (Size : U (locals s 1%nat) = Z.of_nat (basis_width kind)).
  { rewrite <- Equal, Count. apply AguaLPendingBasisWidth.width_word. }
  unfold names in Run. reduce_body Run.
  match type of Run with
  | context [step ?p ?e scan ?start] =>
      destruct (step p e scan start) as [[r middle]|err] eqn:Walk;
        cbn [bind] in Run; [|discriminate]
  end.
  destruct (scan_frame _ _ _ _ Walk) as (Signal & Heap & Len & Kind).
  subst r. cbn [heap locals setLoc setLocs Nat.eqb] in Heap, Len, Kind.
  reduce_body Run.
  destruct (X64Words.eqb (locals middle 5%nat) (locals middle 4%nat));
    reduce_body Run.
  2: { injection Run as Signal Final. subst sig t.
       split; [change (ROM (heap middle)); rewrite Heap; exact Current|exact Len]. }
  unfold compareRows, miss in Run. reduce_body Run.
  rewrite invoke_from_run in Run.
  destruct (run AguaCheckerSourceProgram k "er_to_iw"
    [locals middle 0%nat;locals middle 1%nat] (heap middle))
    as [[er after]|err]; reduce_body Run; [|discriminate].
  rewrite invoke_from_run in Run. cbn [heap setLoc] in Run.
  destruct (run AguaCheckerSourceProgram k "canon_eq_list"
    [hd (W 0) er;hd (W 0) (tl er);locals middle 3%nat;locals middle 4%nat] after)
    as [[reply final]|err]; reduce_body Run; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) reply) (W 0)); reduce_body Run;
    injection Run as Signal Final; subst sig t.
  - apply bad.
  - intro Positive. exists kind. split; [exact (eq_trans Kind Code)|exact (conj Size Other)].
Qed.

Local Opaque trial.
Lemma search_outcome k s sig t :
  ROM (heap s) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) search s = Ok (sig,t) ->
  match sig with Returned vs => Chosen (locals s 1%nat) vs | _ => True end.
Proof.
  revert s. induction k as [|k IH]; intros s Pins Run.
  all: unfold search in Run; reduce_body Run.
  all: destruct (U (locals s 2%nat) <? U (W 4)) eqn:Inside; reduce_body Run;
    [|injection Run as Signal Final; subst sig; exact I].
  all: match type of Run with
    | context [step ?p ?e trial ?start] =>
        destruct (step p e trial start) as [[r mid]|err] eqn:Visit;
        cbn [bind] in Run; [|discriminate]
    end.
  all: pose proof (iteration _ _ _ _ Pins Inside Visit) as Out.
  all: destruct r as [| |vs]; cbn [Outcome] in Out;
    [|contradiction|injection Run as Signal Final; subst sig; exact Out].
  - rewrite exec_zero in Run. discriminate.
  - rewrite exec_unroll in Run. specialize (IH mid (proj1 Out) Run).
    rewrite (proj2 Out) in IH. exact IH.
Qed.

Local Opaque search.
Theorem hit fuel src n m values after :
  ROM m ->
  run AguaCheckerSourceProgram fuel "basis_pin_hit" [src;n] m = Ok (values,after) ->
  Chosen n values.
Proof.
  intros Pins Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pin_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body.
  pose (seed := setLoc (State m (localsInit [src;n])) 2 (W 0)).
  change (bind (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) search seed)
    (fun rt => let '(r,t) := rt in match r with
      | Normal => Ok (Returned [W 0;W 0],t)
      | _ => Ok (r,t)
      end) = Ok (sig,last)) in Body.
  destruct (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) search seed)
    as [[r middle]|err] eqn:Walk; cbn [bind] in Body; [|discriminate].
  pose proof (search_outcome k seed r middle Pins Walk) as Out.
  destruct r as [| |vs].
  - injection Body as Signal Final. subst sig. rewrite Result. apply bad.
  - injection Body as Signal Final. subst sig. rewrite Result.
    intro Test. cbn [retVal hd] in Test. rewrite X64Words.eqb_refl in Test. discriminate.
  - injection Body as Signal Final. subst sig. rewrite Result. exact Out.
Qed.

End AguaLPendingBasisPin.
Print Assumptions AguaLPendingBasisPin.scan_frame AguaLPendingBasisPin.iteration
  AguaLPendingBasisPin.hit.
