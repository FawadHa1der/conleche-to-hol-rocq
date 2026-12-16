(** Executable subset of puts and printf. Decode the selected PC, read
    bytes until NUL and interpret the supported conversions. No source
    classification or expected output is passed to the formatter. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64OutputData
  X64OutputService X64OutputServiceModel.
Import ListNotations X64Words X64 X64Memory X64OutputData
  X64OutputService X64OutputServiceModel.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputFormat.

Fixpoint cRead (fuel : nat) (m : memory) p : option (list Z) :=
  match fuel with
  | O => None
  | Datatypes.S k =>
      match option_map UB (m p) with
      | None => None
      | Some x => if x =? 0 then Some []
                  else option_map (cons x) (cRead k m (add p (W 1)))
      end
  end.

(** Twenty decimal places suffice for a 64-bit unsigned value.
    Only the instance with value 1 is needed below. *)
Fixpoint decimal (fuel : nat) (x : Z) : list Z :=
  match fuel with
  | O => []
  | Datatypes.S k =>
      if x <? 10 then [48 + x]
      else decimal k (x / 10) ++ [48 + x mod 10]
  end.

Definition joined (part rest : option (list Z)) :=
  match part,rest with
  | Some a,Some b => Some (a ++ b)
  | _,_ => None
  end.

Fixpoint printf (m : memory) (fmt : list Z) (args : list word) {struct fmt}
    : option (list Z) :=
  match fmt with
  | [] => Some []
  | x :: tail =>
      if x =? 37 then
        match tail,args with
        | 115 :: more,p :: later =>
            joined (cRead 256 m p) (printf m more later)
        | 108 :: 108 :: 117 :: more,n :: later =>
            joined (Some (decimal 20 (U n))) (printf m more later)
        | _,_ => None
        end
      else option_map (cons x) (printf m tail args)
  end.

Definition formatted (value : Z -> word) (s : state) :=
  let d := machine s in
  let m := dmem d in
  match cRead 256 m (regs d RDI) with
  | None => None
  | Some fmt =>
      if X64Words.eqb (pc s) (value 2642560) then Some (fmt ++ [10])
      else if X64Words.eqb (pc s) (value 2642472) && X64Words.eqb (regs d RAX) (W 0)
      then printf m fmt [regs d RSI;regs d RDX]
      else None
  end.

Local Opaque W U add.
Theorem cRead_exact m p xs fuel :
  CString m p xs -> (List.length xs < fuel)%nat -> cRead fuel m p = Some xs.
Proof.
  revert p fuel. induction xs as [|x xs IH]; intros p [|k] Chars Fit;
    cbn [List.length] in Fit; try lia.
  - pose proof (first_byte _ _ _ Chars) as Head. rewrite offset_zero in Head.
    cbn [cRead]. rewrite Head. reflexivity.
  - pose proof (first_byte _ _ _ Chars) as Head. rewrite offset_zero in Head.
    cbn [hd] in Head. pose proof (proj1 (valid_head _ _ (proj1 Chars))) as Bounds.
    cbn [cRead]. rewrite Head, (proj2 (Z.eqb_neq x 0) ltac:(lia)).
    rewrite (IH _ k (X64OutputServiceModel.advance _ _ _ _ Chars) ltac:(lia)).
    reflexivity.
Qed.

Local Opaque cRead.
Lemma literal m pre fmt args body :
  ~ In 37 pre ->
  printf m fmt args = Some body ->
  printf m (pre ++ fmt) args = Some (pre ++ body).
Proof.
  intros Clear Render. induction pre as [|x pre IH]; [exact Render|].
  assert (Different : x <> 37) by (intro Eq; apply Clear; left; exact Eq).
  assert (Rest : ~ In 37 pre) by (intro Hit; apply Clear; right; exact Hit).
  cbn [app printf]. rewrite (proj2 (Z.eqb_neq _ _) Different), (IH Rest). reflexivity.
Qed.

Lemma two_strings m p q a b :
  cRead 256 m p = Some a -> cRead 256 m q = Some b ->
  printf m [37;115;37;115;10] [p;q] = Some (a ++ b ++ [10]).
Proof.
  intros A B'.
  change (joined (cRead 256 m p) (joined (cRead 256 m q) (Some [10])) =
    Some (a ++ b ++ [10])).
  rewrite A,B'. reflexivity.
Qed.

Lemma unsigned_one m q :
  printf m [111;107;32;37;108;108;117;10] [W 1;q] = Some [111;107;32;49;10].
Proof.
  change (option_map (cons 111) (option_map (cons 107) (option_map (cons 32)
    (joined (Some (decimal 20 (U (W 1)))) (Some [10])))) = Some [111;107;32;49;10]).
  rewrite U_W. reflexivity.
Qed.

Local Opaque printf.
Theorem exact_bytes (value : Z -> word) s xs :
  value 2642560 <> value 2642472 ->
  Invocation value s xs -> (List.length xs <= 212)%nat ->
  formatted value s = Some xs.
Proof.
  intros Different Call Bound. unfold formatted. cbv zeta.
  assert (Other : X64Words.eqb (value 2642472) (value 2642560) = false).
  { apply X64Words.eqb_false. intro Eq. exact (Different (eq_sym Eq)). }
  destruct Call as [text PC String|PC Zero Format One|pre a b PC Zero Clear Format Left Right].
  - rewrite List.length_app in Bound. rewrite PC, X64Words.eqb_refl.
    now rewrite (cRead_exact _ _ _ 256 String ltac:(lia)).
  - rewrite PC, Other, Zero, !X64Words.eqb_refl.
    rewrite (cRead_exact _ _ _ 256 Format ltac:(cbn [List.length]; lia)), One.
    cbn [andb]. apply unsigned_one.
  - rewrite !List.length_app in Bound.
    rewrite PC, Other, Zero, !X64Words.eqb_refl.
    rewrite (cRead_exact _ _ _ 256 Format ltac:(rewrite List.length_app; cbn [List.length]; lia)).
    cbn [andb]. apply literal; [exact Clear|].
    apply two_strings.
    + exact (cRead_exact _ _ _ 256 Left ltac:(lia)).
    + exact (cRead_exact _ _ _ 256 Right ltac:(lia)).
Qed.

End X64OutputFormat.
Print Assumptions X64OutputFormat.cRead_exact X64OutputFormat.two_strings
  X64OutputFormat.unsigned_one X64OutputFormat.exact_bytes.
