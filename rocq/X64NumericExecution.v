(** A scalar step from the current registers and memory. The step
    function takes no label table, instruction map or code image.
    It uses an empty spelling for a relative transfer, whose address
    comes from the signed displacement in this same instruction window. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64LoadedExecution X64DecodeChecker X64SizedImage X64DecodeRebase
  X64NumericDecode X64ExecutionBound.
Import X64Words X64 X64Memory X64SetupStoreBytes X64LoadedExecution
  X64DecodeChecker X64SizedImage X64DecodeRebase X64NumericDecode
  X64ExecutionBound.
Unset Implicit Arguments.
Module X64NumericExecution.

Definition numericExecute (s : state) : effect state :=
  let p := pc s in
  let window := currentBytes (dmem (machine s)) p 15 in
  match numericDecode p window with
  | None => Invalid
  | Some (op,width) =>
    let n := offset p width in
    ExecAccess p n
      (interp (fun _ => numericTarget p window) n op (machine s)
        (fun d => Done (State d n)) (fun a d => Done (State d a)))
  end.

Lemma erase_interp A symbols destination nextPC op d
    (next : data -> effect A) (jump : word -> data -> effect A) :
  (transfer op = true -> symbols (targetName op) = destination) ->
  interp (fun _ => destination) nextPC (erase op) d next jump =
  interp symbols nextPC op d next jump.
Proof.
  destruct op; intro H; try reflexivity;
    specialize (H eq_refl); cbn [targetName] in H;
    cbn [erase interp]; now rewrite H.
Qed.

Lemma numeric_step e s P :
  All P (loadedExecute (labels e) (checkerDecode e) s) ->
  All P (numericExecute s).
Proof.
  unfold numericExecute, loadedExecute, execute. cbn [fetch labels].
  unfold loadedFetch, checkerDecode.
  destruct (decodeAt (labels e) (transferName e (pc s)) (pc s)
    (currentBytes (dmem (machine s)) (pc s) 15)) as [[op n]|] eqn:Decoded;
    [|contradiction].
  destruct (numeric_decoding _ _ _ _ _ _ Decoded) as [Read Target].
  rewrite Read, (erase_interp _ _ _ _ _ _ _ _ Target).
  exact (fun H => H).
Qed.

Theorem numeric_execution e (P Q : state -> Prop) s :
  LoadedEventually (labels e) (checkerDecode e) P s ->
  (forall t, P t -> Q t) ->
  Terminates numericExecute Q s.
Proof.
  intros Run Post. induction Run as [s Stop|s R Step More IH].
  - apply stops, Post, Stop.
  - eapply advances; [exact (numeric_step e s R Step)|exact IH].
Qed.

End X64NumericExecution.
Print Assumptions X64NumericExecution.numeric_step.
Print Assumptions X64NumericExecution.numeric_execution.
