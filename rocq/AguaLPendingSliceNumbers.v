(** Decimal accumulation and the three early publications of a level
    list. The input and prelude parsers share the same append proof. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLProtectedControlCell
  AguaLFrontNatDecCode AguaLFrontUniversePutCode
  AguaLPendingSliceCount AguaCheckerSourceProgram AguaCheckerSourceData.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads AguaLProtectedControlCell
  AguaLFrontNatDecCode AguaLFrontUniversePutCode AguaLPendingSliceCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceNumbers.
Local Notation P := AguaCheckerSourceProgram.
Definition decimal chunk := body (exactNatDec chunk "nat_mad").
Definition scan limit byte num read :=
  Seq (Ite (Compare Ule limit (Var 1)) finish Skip)
  (Seq (Assign 4 byte)
  (Seq (Ite (Compare Eq (Var 4) (Const (W 93))) finish Skip)
  (Ite (CAnd (Compare Ule (Const (W 48)) (Var 4)) (Compare Ule (Var 4) (Const (W 57))))
    (universePutNumber num read "level_get") (Assign 1 (Binary BAdd (Var 1) (Const (W 1))))))).
Definition levels limit byte num read :=
  setup 8 9 (Seq (Assign 1 (Binary BAdd (Var 0) (Const (W 1))))
  (Seq (While (Compare Eq (Const (W 0)) (Const (W 0))) (scan limit byte num read))
    (Return [Const (W 0);Const (W 0)]))).

Lemma live_decimal : lookup P "nat_dec" = Some (exactNatDec "dec_chunk" "nat_mad").
Proof. reflexivity. Qed.
Lemma rom_decimal : lookup P "pre_nat_dec" = Some (exactNatDec "pre_dec_chunk" "nat_mad").
Proof. reflexivity. Qed.
Lemma live_list : lookup P "ls_put" = Some (FunDecl 1 10
  (levels (Len8 243) (Ld8 243 (Var 1)) "num_end" "read_nat")).
Proof. reflexivity. Qed.
Lemma rom_list : lookup P "pre_ls_put" = Some (FunDecl 1 10
  (levels (Const (W 15700)) (Ldc AguaCheckerSourceData0010 (Var 1)) "pre_num_end" "pre_read_nat")).
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U exec invoke add sub.
Lemma digit chunk : helpers chunk = true -> Keeps (Held 9 10) (natDecIteration chunk "nat_mad").
Proof.
  intro Good. unfold natDecIteration,natDecCalculate.
  apply sequence; [apply unchanged;reflexivity|].
  apply sequence; [apply unchanged;reflexivity|].
  apply sequence.
  { apply unchanged. unfold fixed,aside. cbn [AguaLProtectedControlCell.controlSafeb].
    rewrite Good. reflexivity. }
  apply sequence; [apply unchanged;reflexivity|].
  apply sequence; [|apply unchanged;reflexivity].
  unfold natDecAppend. apply branch; [|apply unchanged;reflexivity].
  apply sequence; [apply unchanged;reflexivity|].
  exact (pushed 9 10 8 eq_refl).
Qed.

Lemma counted chunk k s :
  helpers chunk = true -> locals s 3 = W 0 -> Track k (decimal chunk) s.
Proof.
  intros Good Zero.
  change (Track k (setup 9 10 (Seq (Assign 4 (Var 0))
    (Seq (natDecLoop chunk "nat_mad") finish))) s).
  apply start; [right;split;reflexivity|exact Zero|].
  intros t Held0. apply (past _ 9 10); [reflexivity|reflexivity| |exact Held0].
  intros u Held1. apply (through _ 9 10); [reflexivity| | |exact Held1].
  - unfold natDecLoop. apply loop; [reflexivity|exact (digit _ Good)].
  - intros w Held2. exact (publish _ 9 10 w Held2).
Qed.

(** If a check leads to a publication, its following Return excludes
    a Normal continuation, even if the output store were to succeed. *)
Lemma done Q : Keeps Q finish.
Proof.
  intros k s t _ Run. unfold finish in Run.
  destruct (seq_normal _ _ _ _ _ Run) as (u & _ & Bad). discriminate Bad.
Qed.
Lemma checked test k s tail :
  (forall u, Held 8 9 u -> Track k tail u) ->
  Held 8 9 s -> Track k (Seq (Ite test finish Skip) tail) s.
Proof.
  intros Next Start. split.
  - split; [exact (publish k 8 9 s Start)|exact I].
  - intros u Run. apply Next.
    exact (branch (Held 8 9) test _ _ (done _) (unchanged 8 9 Skip eq_refl) _ s u Start Run).
Qed.
Lemma append : Keeps (Held 8 9) universePutAppend.
Proof.
  unfold universePutAppend. apply sequence; [apply unchanged;reflexivity|].
  intros k s t Start Run.
  destruct (seq_normal _ _ _ _ _ Run) as (u & Store & Rest).
  destruct (seq_normal _ _ _ _ _ Rest) as (v & Inc & Move).
  assert (Pair : step P (exec P k) (push 8 9 7) s = Ok (Normal,v)).
  { exact (normal_seq _ _ _ _ _ _ Store Inc). }
  exact (unchanged 8 9 (Assign 1 (Var 5)) eq_refl k v t
    (pushed 8 9 7 eq_refl k s v Start Pair) Move).
Qed.
Lemma more limit byte num read :
  helpers num = true -> helpers read = true -> Keeps (Held 8 9) (scan limit byte num read).
Proof.
  intros Num Read. unfold scan.
  apply sequence; [apply branch; [apply done|apply unchanged;reflexivity]|].
  apply sequence; [apply unchanged;reflexivity|].
  apply sequence; [apply branch; [apply done|apply unchanged;reflexivity]|].
  apply branch; [|apply unchanged;reflexivity].
  unfold universePutNumber. apply sequence.
  { apply unchanged. unfold fixed,aside. cbn [AguaLProtectedControlCell.controlSafeb].
    rewrite Num. reflexivity. }
  apply sequence; [apply branch; [exact (done _)|apply unchanged;reflexivity]|].
  apply sequence.
  { apply unchanged. unfold fixed,aside. cbn [AguaLProtectedControlCell.controlSafeb].
    rewrite Read. reflexivity. }
  apply sequence; [apply unchanged;reflexivity|].
  apply sequence; [apply unchanged;reflexivity|exact append].
Qed.

Lemma iteration limit byte num read k s :
  helpers num = true -> Held 8 9 s -> Track k (scan limit byte num read) s.
Proof.
  intros Num Start. unfold scan. apply checked; [|exact Start].
  intros t Old. apply (past _ 8 9); [reflexivity|reflexivity| |exact Old].
  intros u Mid. apply checked; [|exact Mid].
  intros v Before. split; [|exact I]. unfold universePutNumber.
  apply (past _ 8 9); [reflexivity| | |exact Before].
  - unfold fixed,aside. cbn [AguaLProtectedControlCell.controlSafeb]. rewrite Num. reflexivity.
  - intros w Now. apply checked; [|exact Now]. intros z _. apply quiet. reflexivity.
Qed.

Theorem listed limit byte num read k s :
  helpers num = true -> helpers read = true ->
  locals s 3 = W 0 -> Track k (levels limit byte num read) s.
Proof.
  intros Num Read Zero. unfold levels. apply start; [left;split;reflexivity|exact Zero|].
  intros t Init. apply (past _ 8 9); [reflexivity|reflexivity| |exact Init].
  intros u Have. split; [|intros;exact I].
  exists (Held 8 9). split; [exact Have|]. split.
  - exact (more limit byte num read Num Read).
  - intros n v Mid. exact (iteration limit byte num read n v Num Mid).
Qed.
End AguaLPendingSliceNumbers.
Print Assumptions AguaLPendingSliceNumbers.digit AguaLPendingSliceNumbers.counted
  AguaLPendingSliceNumbers.more AguaLPendingSliceNumbers.iteration AguaLPendingSliceNumbers.listed.
