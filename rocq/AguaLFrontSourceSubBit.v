(** Exact numeric field bits coincide with the source parser's real slot
    masks for every key in every small name/expression object. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes Scan AguaLFrontKeyOracle AguaLFrontSubBitValue.
Import ScanTypes AguaLFrontKeyOracle AguaLFrontSubBitValue.
Unset Implicit Arguments.
Module AguaLFrontSourceSubBit.
Definition fieldBit {State}(fields:Key->option(Scan.Slot State))key :=
 match fields key with Some slot=>Scan.slotMask slot |None=>0 end.
Theorem application key : subBitNatural(keyCode kApp)(keyCode key)=fieldBit Scan.appFields key.
Proof. destruct key;reflexivity. Qed.
Theorem lambda key : subBitNatural(keyCode kLam)(keyCode key)=fieldBit Scan.binderFields key.
Proof. destruct key;reflexivity. Qed.
Theorem forall_expression key : subBitNatural(keyCode kForallE)(keyCode key)=fieldBit Scan.binderFields key.
Proof. destruct key;reflexivity. Qed.
Theorem let_expression key : subBitNatural(keyCode kLetE)(keyCode key)=fieldBit Scan.letFields key.
Proof. destruct key;reflexivity. Qed.
Theorem constant key : subBitNatural(keyCode kConst)(keyCode key)=fieldBit Scan.constFields key.
Proof. destruct key;reflexivity. Qed.
Theorem projection key : subBitNatural(keyCode kProj)(keyCode key)=fieldBit Scan.projFields key.
Proof. destruct key;reflexivity. Qed.
Theorem string_name key : subBitNatural(keyCode kStr)(keyCode key)=fieldBit Scan.strNameFields key.
Proof. destruct key;reflexivity. Qed.
Theorem numeric_name key : subBitNatural(keyCode kNum)(keyCode key)=fieldBit Scan.numNameFields key.
Proof. destruct key;reflexivity. Qed.
End AguaLFrontSourceSubBit.
Print Assumptions AguaLFrontSourceSubBit.application.
Print Assumptions AguaLFrontSourceSubBit.let_expression.
Print Assumptions AguaLFrontSourceSubBit.numeric_name.
