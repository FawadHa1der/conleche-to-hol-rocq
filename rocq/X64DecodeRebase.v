(** Moving a decoded instruction and its relative target by the same
    load bias preserves the encoding. All address arithmetic wraps at
    64 bits. Other instructions need no relation between the symbols. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64DecodeChecker.
Import ListNotations X64Words X64 X64Memory X64DecodeChecker.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DecodeRebase.

Definition transfer (op : instruction) : bool :=
  match op with
  | Jump _ | JumpIf _ _ | Call _ => true
  | _ => false
  end.

Lemma relative_address x width z :
  add (offset (W x) width) (W z) = W (x + Z.of_nat width + U (W z)).
Proof.
  unfold offset. rewrite (U_W x), W_add_mod.
  unfold add. rewrite (U_W (x + Z.of_nat width)). apply W_add_mod.
Qed.

Lemma rebase_address x bias width z :
  add (offset (W (x + bias)) width) (W z) =
    W (U (add (offset (W x) width) (W z)) + bias).
Proof.
  rewrite !relative_address, (U_W (x + Z.of_nat width + U (W z))), W_add_mod.
  f_equal. lia.
Qed.

Lemma relative_rebase (a b : string -> word) name x bias (mk : string -> instruction)
    width dispWidth bytes op n :
  transfer (mk name) = true ->
  relative a name (W x) mk width dispWidth bytes = Some (op,n) ->
  (transfer op = true -> b name = W (U (a name) + bias)) ->
  relative b name (W (x + bias)) mk width dispWidth bytes = Some (op,n).
Proof.
  intros Branch Decode Shift.
  destruct (relative_sound a name (W x) mk width dispWidth bytes (op,n) Decode)
    as (z & Read & Target & Result).
  injection Result as Op Width. subst op n.
  unfold relative. rewrite Read, rebase_address, Target, (Shift Branch), eqb_refl.
  reflexivity.
Qed.

Lemma relativeCond_rebase (a b : string -> word) name x bias cc width dispWidth bytes op n :
  relativeCond a name (W x) cc width dispWidth bytes = Some (op,n) ->
  (transfer op = true -> b name = W (U (a name) + bias)) ->
  relativeCond b name (W (x + bias)) cc width dispWidth bytes = Some (op,n).
Proof.
  unfold relativeCond. destruct (decodeCondition cc) as [c|]; [|discriminate].
  exact (relative_rebase a b name x bias (JumpIf c) width dispWidth bytes op n eq_refl).
Qed.

(** Split only the integer patterns in the first opcode byte. In
    particular the ModR/M and immediate decoders are independent of PC. *)
Local Ltac opcode_cases :=
  cbn beta iota zeta;
  repeat match goal with
    | |- context [match ?v with _ => _ end] =>
      is_var v; let T := type of v in
      first [constr_eq T Z | constr_eq T positive];
      destruct v; cbn beta iota zeta
  end.

Theorem decode_rebase (a b : string -> word) (name : string) (x bias : Z) bytes op n :
  decodeAt a name (W x) bytes = Some (op,n) ->
  (transfer op = true -> b name = W (U (a name) + bias)) ->
  decodeAt b name (W (x + bias)) bytes = Some (op,n).
Proof.
  destruct bytes as [|byte0 xs]; [discriminate|]. unfold decodeAt.
  generalize (UB byte0). intro opcode. opcode_cases.
  all: lazymatch goal with
  | |- context [Z.leb 64 ?code] =>
      destruct ((64 <=? code) && (code <? 80)); [intros D _; exact D|];
      destruct ((112 <=? code) && (code <? 128));
        [exact (relativeCond_rebase a b name x bias (code - 112) 2 1 xs op n)
        |intros D _; exact D]
  | |- context [relative _ _ _ ?mk ?width ?k _] =>
      exact (relative_rebase a b name x bias mk width k xs op n eq_refl)
  | |- context [Some (Ret,1%nat)] => intros D _; exact D
  | |- context [match ?input with _ => _ end] =>
      destruct input as [|c rest]; [discriminate|];
      exact (relativeCond_rebase a b name x bias (UB c - 128) 6 4 rest op n)
  end.
Qed.

End X64DecodeRebase.
Print Assumptions X64DecodeRebase.decode_rebase.
