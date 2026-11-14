(** A one-escape decomposition of the pinned list parser.  A malformed low
    surrogate lookahead is left unconsumed, exactly as in Scan.unescape. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan.
Import ListNotations ScanTypes.
Set Implicit Arguments.
Module ScanEscapeStep.

Definition surrogate (v : nat) (r : Bytes) : nat * Bytes :=
  match r with
  | 92 :: 117 :: a :: b :: c :: d :: r' =>
    if Nat.eqb a 100 || Nat.eqb a 68 then
      match Scan.hex4 a b c d with
      | Some w => if 56320 <=? w then
          ((v mod 1024)*1024+(w mod 1024)+65536,r') else (65533,r)
      | None => (65533,r)
      end
    else (65533,r)
  | _ => (65533,r)
  end.

Definition unicode (r : Bytes) : option (nat * Bytes) :=
  match r with
  | a :: b :: c :: d :: rest =>
    match Scan.hex4 a b c d with
    | Some v =>
      if (v <? 55296) || (57344 <=? v) then Some (v,rest)
      else if 56320 <=? v then Some (65533,rest)
      else Some (surrogate v rest)
    | None => None
    end
  | _ => None
  end.

Definition afterSlash d (rest : Bytes) : option (nat * Bytes) :=
  match Scan.simpleEscape d with
  | Some c => Some (c,rest)
  | None => if Nat.eqb d 117 then unicode rest else None
  end.

Definition resume (r : option (nat * Bytes)) : option Bytes :=
  match r with
  | Some (cp,rest) => option_map (app (Scan.utf8Of cp)) (Scan.unescape rest)
  | None => None
  end.

Lemma simple_ascii d c : Scan.simpleEscape d = Some c -> c < 128.
Proof.
  intro E. do 117 (destruct d as [|d];
    [cbn [Scan.simpleEscape] in E; inversion E; lia|]).
  discriminate.
Qed.

Lemma simple_utf8 d c : Scan.simpleEscape d = Some c -> Scan.utf8Of c = [c].
Proof.
  intro E. pose proof (simple_ascii d E) as H.
  unfold Scan.utf8Of. assert ((c <? 128) = true) by (apply Nat.ltb_lt; exact H).
  rewrite H0; reflexivity.
Qed.

Lemma unescape_raw c rest : c <> 92 ->
  Scan.unescape (c :: rest) = option_map (cons c) (Scan.unescape rest).
Proof.
  intro H. do 93 (destruct c as [|c]; [first [reflexivity | contradiction]|]).
  reflexivity.
Qed.

Local Opaque Scan.utf8Of Scan.hex4.

Lemma unescape_slash d rest :
  Scan.unescape (92 :: d :: rest) = resume (afterSlash d rest).
Proof.
  unfold afterSlash. cbn [Scan.unescape].
  destruct (Scan.simpleEscape d) as [c|] eqn:E.
  - change (option_map (cons c) (Scan.unescape rest) = option_map (app (Scan.utf8Of c)) (Scan.unescape rest)). rewrite (simple_utf8 d E). reflexivity.
  - destruct (Nat.eqb d 117); [|reflexivity].
    unfold unicode. destruct rest as [|a [|b [|c [|h r]]]]; try reflexivity.
    destruct (Scan.hex4 a b c h) as [v|]; [|reflexivity].
    destruct ((v <? 55296) || (57344 <=? v)); [reflexivity|].
    destruct (56320 <=? v); [reflexivity|].
    unfold surrogate.
    destruct r as [|x r]; [reflexivity|].
    do 92 (destruct x as [|x]; [reflexivity|]).
    destruct x as [|x]; [|reflexivity].
    destruct r as [|y r]; [reflexivity|].
    do 117 (destruct y as [|y]; [reflexivity|]).
    destruct y as [|y]; [|reflexivity].
    destruct r as [|a' [|b' [|c' [|d' r']]]]; try reflexivity.
    destruct (Nat.eqb a' 100 || Nat.eqb a' 68); [|reflexivity].
    destruct (Scan.hex4 a' b' c' d') as [w|]; [|reflexivity].
    destruct (56320 <=? w); reflexivity.
Qed.

Inductive Step := Done | Bad | Emit (output rest : Bytes).
Definition step (input : Bytes) : Step :=
  match input with
  | [] => Done
  | c :: rest =>
    if Nat.eqb c 92 then
      match rest with
      | [] => Bad
      | d :: rest => match afterSlash d rest with
        | Some (cp,last) => Emit (Scan.utf8Of cp) last
        | None => Bad
        end
      end
    else Emit [c] rest
  end.

Theorem unescape_step input : Scan.unescape input =
  match step input with
  | Done => Some []
  | Bad => None
  | Emit output rest => option_map (app output) (Scan.unescape rest)
  end.
Proof.
  destruct input as [|c rest]; [reflexivity|].
  unfold step; destruct (Nat.eqb c 92) eqn:E.
  - apply Nat.eqb_eq in E; subst c. destruct rest as [|d rest]; [reflexivity|].
    rewrite unescape_slash. unfold resume.
    destruct (afterSlash d rest) as [[cp last]|]; reflexivity.
  - apply Nat.eqb_neq in E; rewrite unescape_raw by exact E; reflexivity.
Qed.

End ScanEscapeStep.
Print Assumptions ScanEscapeStep.unescape_slash.
Print Assumptions ScanEscapeStep.unescape_step.
