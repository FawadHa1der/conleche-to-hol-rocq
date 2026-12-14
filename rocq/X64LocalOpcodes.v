(** Prefix, register and immediate decoding cannot produce a relative
    jump or call. The symbol table plays no part in these decoders. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64DecodeRM X64DecodeAlu
  X64DecodeChecker X64DecodeRebase.
Import ListNotations X64Words X64 X64DecodeRM X64DecodeAlu
  X64DecodeChecker X64DecodeRebase.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64LocalOpcodes.

Local Definition localResult (r : option (instruction * nat)) : Prop :=
  match r with
  | Some (op,_) => transfer op = false
  | None => True
  end.

Local Ltac opcode_cases :=
  cbn beta iota zeta;
  repeat match goal with
    | |- context [match ?v with _ => _ end] =>
      is_var v; let T := type of v in
      first [constr_eq T Z | constr_eq T positive];
      destruct v; cbn beta iota zeta
  end.

(** The opcode table supplies instruction constructors for the two
    arithmetic forms with an explicit destination. Check those constructors
    independently of which operands are eventually decoded. *)
Local Definition localForm (form : option aluForm) : Prop :=
  match form with
  | Some (RegisterForm _ emit) => forall dst src, transfer (emit dst src) = false
  | Some (AccumulatorForm emit) => forall src, transfer (emit src) = false
  | _ => True
  end.

Local Lemma local_form opcode : localForm (aluOpcode opcode).
Proof.
  unfold aluOpcode. opcode_cases.
  all: cbn [localForm]; first [exact I | intros; reflexivity].
Qed.

Local Lemma local_immediate width used xs (emit : operand -> instruction) :
  (forall src, transfer (emit src) = false) ->
  localResult (aluImmediate width used xs emit).
Proof.
  intro Emit. unfold aluImmediate.
  destruct (signedLE width (skipn used xs)) as [z|]; [exact (Emit (Imm z))|exact I].
Qed.

Local Lemma local_alu rex opcode xs : localResult (decodeALU rex opcode xs).
Proof.
  unfold decodeALU. destruct ((72 <=? rex) && (rex <=? 79)); [|exact I].
  destruct (aluOpcode opcode) as [form|] eqn:Code; [|exact I].
  pose proof (local_form opcode) as Form. rewrite Code in Form.
  destruct form as [dir emit|emit|width|width|amount|].
  - unfold aluRegisters. destruct (decodeRM rex xs) as [[[r d] n]|]; [|exact I].
    destruct dir; [exact (Form (Reg r) (RM d))|exact (Form d (RM (Reg r)))].
  - apply local_immediate. exact Form.
  - unfold aluIMul. destruct (decodeRM rex xs) as [[[dst src] n]|]; [|exact I].
    destruct src as [r|a]; [|exact I]. destruct (reg_eq_dec r dst); [|exact I].
    apply local_immediate. intros. reflexivity.
  - unfold aluGroup. destruct (decodeRM rex xs) as [[[field dst] n]|]; [|exact I].
    destruct field; cbn [aluGroupOp]; try exact I.
    all: apply local_immediate; intros; reflexivity.
  - unfold aluShift. destruct (decodeRM rex xs) as [[[field dst] n]|]; [|exact I].
    destruct (aluShiftOp field); [|exact I]. destruct amount; [reflexivity|].
    destruct (skipn n xs); [exact I|reflexivity].
  - destruct (decodeRM rex xs) as [[[field src] n]|]; [|exact I].
    destruct field; first [exact I | reflexivity].
Qed.

Local Lemma local_move rex opcode xs : localResult (decodeMove rex opcode xs).
Proof.
  unfold decodeMove. destruct (decodeRM rex xs) as [[[r d] n]|]; [|exact I].
  opcode_cases.
  all: lazymatch goal with
  | |- context [Z.leb 72 ?prefix] => destruct (72 <=? prefix); reflexivity
  | |- context [signedLE 4%nat ?input] =>
      destruct r; try exact I; destruct (signedLE 4 input); [reflexivity|exact I]
  | |- context [match ?dest with _ => _ end] => destruct dest; [exact I|reflexivity]
  | _ => exact I
  end.
Qed.

Local Lemma local_escape rex xs : localResult (decodeWideEscape rex xs).
Proof.
  destruct xs as [|b xs]; [exact I|]. unfold decodeWideEscape.
  destruct (decodeRM rex xs) as [[[r d] n]|]; [|exact I].
  generalize (UB b). intro opcode. opcode_cases.
  all: lazymatch goal with
  | |- context [decodeCondition ?cc] => destruct (decodeCondition cc); [reflexivity|exact I]
  | |- context [match ?dest with _ => _ end] => destruct dest; [exact I|reflexivity]
  | _ => reflexivity
  end.
Qed.

Local Lemma local_wide_other rex opcode xs :
  localResult (if (184 <=? opcode) && (opcode <=? 191) then
    match regOf (opcode - 184 + 8 * (rex mod 2)), signedLE 8 xs with
    | Some r,Some z => Some (Mov64 (Reg r) (Imm z),8%nat)
    | _,_ => None
    end
    else decodeALU rex opcode xs).
Proof.
  destruct ((184 <=? opcode) && (opcode <=? 191)); [|apply local_alu].
  destruct (regOf (opcode - 184 + 8 * (rex mod 2))); [|exact I].
  destruct (signedLE 8 xs); [reflexivity|exact I].
Qed.

Local Lemma local_wide rex opcode xs : localResult (decodeWide rex opcode xs).
Proof.
  unfold decodeWide. opcode_cases.
  all: lazymatch goal with
  | |- context [decodeWideEscape _ _] => apply local_escape
  | |- context [decodeMove _ _ _] => apply local_move
  | |- context [decodeALU _ ?code _] => exact (local_wide_other rex code xs)
  end.
Qed.

Local Lemma local_stack rex opcode : localResult (decodeStack rex opcode).
Proof.
  unfold decodeStack. destruct ((80 <=? opcode) && (opcode <=? 95)); [|exact I].
  destruct (regOf (opcode mod 8 + 8 * (rex mod 2))); [|exact I].
  destruct (opcode <? 88); reflexivity.
Qed.

Local Lemma local_prefixed rex opcode xs : localResult (decodePrefixed rex opcode xs).
Proof.
  unfold decodePrefixed. destruct (72 <=? rex); [apply local_wide|].
  opcode_cases.
  all: lazymatch goal with
  | |- context [decodeMove _ _ _] => apply local_move
  | |- context [decodeStack _ _] => apply local_stack
  end.
Qed.

Theorem local_widen extra rex opcode xs op n :
  widen extra (decodePrefixed rex opcode xs) = Some (op,n) ->
  X64DecodeRebase.transfer op = false.
Proof.
  destruct (decodePrefixed rex opcode xs) as [[i k]|] eqn:Decode; [|discriminate].
  pose proof (local_prefixed rex opcode xs) as LocalOp. rewrite Decode in LocalOp.
  cbn [widen]. intro Success. injection Success as Op Width. subst op.
  exact LocalOp.
Qed.

End X64LocalOpcodes.
Print Assumptions X64LocalOpcodes.local_widen.
