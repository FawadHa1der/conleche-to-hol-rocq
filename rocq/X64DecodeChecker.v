(** Direct byte decoder for the scalar forms emitted by the checker.
    The only symbol supplied by the layout is the spelling of a relative
    destination. Multiple source labels may share that address. The
    displacement is read from the bytes and checked against the address.
    Unsupported and truncated forms return None. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Memory X64DecodeRM X64DecodeAlu.
Import ListNotations X64Words X64 X64Memory X64DecodeRM X64DecodeAlu.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DecodeChecker.

Definition decodeCondition (n : Z) : option condition :=
  match n with
  | 0 => Some CO | 1 => Some CNO | 2 => Some CB | 3 => Some CAE
  | 4 => Some CE | 5 => Some CNE | 6 => Some CBE | 7 => Some CA
  | 8 => Some CS | 9 => Some CNS | 10 => Some CP | 11 => Some CNP
  | 12 => Some CL | 13 => Some CGE | 14 => Some CLE | 15 => Some CG
  | _ => None
  end.

Definition widen (extra : nat) (r : option (instruction * nat)) :=
  match r with Some (op,n) => Some (op,(extra+n)%nat) | None => None end.

Definition decodeMove rex opcode xs : option (instruction * nat) :=
  match decodeRM rex xs with
  | None => None
  | Some (r,d,n) =>
    match opcode with
    | 137 =>
        if 72 <=? rex then Some (Mov64 d (RM (Reg r)),n)
        else Some (Mov32 d (Reg r),n)
    | 139 =>
        if 72 <=? rex then Some (Mov64 (Reg r) (RM d),n)
        else Some (Mov32 (Reg r) d,n)
    | 141 => match d with Mem a => Some (Lea r a,n) | _ => None end
    | 199 =>
        match r,signedLE 4 (skipn n xs) with
        | RAX,Some z => Some (Mov64 d (Imm z),(n+4)%nat)
        | _,_ => None
        end
    | _ => None
    end
  end.

Definition decodeWideEscape rex xs : option (instruction * nat) :=
  match xs with
  | [] => None
  | x::tail =>
    match decodeRM rex tail with
    | None => None
    | Some (r,d,n) =>
      let size := Datatypes.S n in
      match UB x with
      | 175 => Some (IMul r (RM d),size)
      | 182 => match d with Mem a => Some (MovZX8 r a,size) | _ => None end
      | op =>
        match decodeCondition (op - 64) with
        | Some cc => Some (Cmov cc r d,size)
        | None => None
        end
      end
    end
  end.

Definition decodeWide rex opcode xs : option (instruction * nat) :=
  match opcode with
  | 15 => decodeWideEscape rex xs
  | 137 | 139 | 141 | 199 => decodeMove rex opcode xs
  | _ =>
      if (184 <=? opcode) && (opcode <=? 191) then
        match regOf (opcode - 184 + 8 * (rex mod 2)), signedLE 8 xs with
        | Some r,Some z => Some (Mov64 (Reg r) (Imm z),8%nat)
        | _,_ => None
        end
      else decodeALU rex opcode xs
  end.

Definition decodeStack rex opcode : option (instruction * nat) :=
  if (80 <=? opcode) && (opcode <=? 95) then
    match regOf (opcode mod 8 + 8 * (rex mod 2)) with
    | Some r => Some ((if opcode <? 88 then Push (RM (Reg r)) else Pop (Reg r)),0%nat)
    | None => None
    end
  else None.

Definition decodePrefixed rex opcode xs :=
  if 72 <=? rex then decodeWide rex opcode xs else
  match opcode with
  | 137 | 139 => decodeMove rex opcode xs
  | _ => decodeStack rex opcode
  end.

Definition relative (symbols : string -> word) (name : string) (pc : word)
    (op : string -> instruction) (width dispWidth : nat) xs :=
  match signedLE dispWidth xs with
  | Some z =>
      if eqb (add (offset pc width) (W z)) (symbols name)
      then Some (op name,width) else None
  | None => None
  end.

Definition relativeCond symbols name pc cc width dispWidth xs :=
  match decodeCondition cc with
  | Some c => relative symbols name pc (JumpIf c) width dispWidth xs
  | None => None
  end.

Definition decodeAt symbols name p (bytes : list byte) : option (instruction * nat) :=
  match bytes with
  | [] => None
  | b::xs =>
    match UB b with
    | 195 => Some (Ret,1%nat)
    | 232 => relative symbols name p Call 5 4 xs
    | 233 => relative symbols name p Jump 5 4 xs
    | 235 => relative symbols name p Jump 2 1 xs
    | 15 =>
      match xs with
      | c::tail => relativeCond symbols name p (UB c - 128) 6 4 tail
      | [] => None
      end
    | op =>
      if (64 <=? op) && (op <? 80) then
        match xs with
        | c::tail => widen 2 (decodePrefixed op (UB c) tail)
        | [] => None
        end
      else if (112 <=? op) && (op <? 128) then relativeCond symbols name p (op - 112) 2 1 xs
      else widen 1 (decodePrefixed 0 op xs)
    end
  end.

Definition transferName (e : executable) p :=
  match fetch e p with
  | Some (Jump name,_) | Some (Call name,_) | Some (JumpIf _ name,_) => name
  | _ => EmptyString
  end.
Definition checkerDecode (e : executable) p := decodeAt (labels e) (transferName e p) p.

Lemma relative_sound symbols name p op n k bytes decoded :
  relative symbols name p op n k bytes = Some decoded ->
  exists z, signedLE k bytes = Some z /\
    add (offset p n) (W z) = symbols name /\ decoded = (op name,n).
Proof.
  unfold relative. destruct (signedLE k bytes) as [z|] eqn:Read; [|discriminate].
  destruct (eqb _ _) eqn:Branch; [|discriminate]. intro D.
  exists z. split; [reflexivity|]. split; [now apply eqb_spec|congruence].
Qed.

(** The first instructions of the actual text range. *)
Lemma decode_start_a symbols name p tail :
  decodeAt symbols name p (map B [72;184;0;0;0;0;176;5;0;0] ++ tail) =
    Some (Mov64 (Reg RAX) (Imm 6253472382976),10%nat).
Proof. reflexivity. Qed.
Lemma decode_start_compare symbols name p tail :
  decodeAt symbols name p (map B [73;57;193] ++ tail) =
    Some (Cmp (Reg R9) (RM (Reg RAX)),3%nat).
Proof. reflexivity. Qed.
Lemma decode_start_setup symbols name p tail :
  add (offset p 6) (W 175003) = symbols name ->
  decodeAt symbols name p (map B [15;130;155;171;2;0] ++ tail) =
    Some (JumpIf CB name,6%nat).
Proof.
  intro Target. change ((if eqb (add (offset p 6) (W 175003)) (symbols name)
    then Some (JumpIf CB name,6%nat) else None) = Some (JumpIf CB name,6%nat)).
  rewrite Target, eqb_refl. reflexivity.
Qed.

End X64DecodeChecker.
Print Assumptions X64DecodeChecker.relative_sound.
Print Assumptions X64DecodeChecker.decode_start_setup.
