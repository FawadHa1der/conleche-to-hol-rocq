(** Viewing a ROM-specialized call as the ordinary input program changes
    exactly its byte source and keeps every mutable word/global/local cell. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInputSpecialization.
Import ListNotations X64Words AguaL AguaLInputSpecialization.
Unset Implicit Arguments.
Module AguaLInputView.
Definition inputMemory input data m:=Mem(fun a=>if Nat.eqb a input then data else bytes m a)(words m)(globals m).
Definition inputState input data s:=State(inputMemory input data(heap s))(locals s).
Theorem input_bytes_same input data m:bytes(inputMemory input data m)input=data.
Proof. unfold inputMemory;cbn[bytes];rewrite Nat.eqb_refl;reflexivity. Qed.
Theorem input_bytes_other input data m array:array<>input->bytes(inputMemory input data m)array=bytes m array.
Proof. intro Different;unfold inputMemory;cbn[bytes];apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem input_source input data m source:src8(inputMemory input data m)source=src8 m(specializeBytes input data source).
Proof. destruct source as[array|literal];[cbn[src8 specializeBytes inputMemory bytes];destruct(Nat.eqb array input);reflexivity|reflexivity]. Qed.
Theorem input_local input data s slot value:
 inputState input data(setLoc s slot value)=setLoc(inputState input data s)slot value.
Proof. reflexivity. Qed.
Theorem input_locals input data s slots values:
 inputState input data(setLocs s slots values)=setLocs(inputState input data s)slots values.
Proof. revert s values;induction slots;intros s values;cbn[setLocs];[reflexivity|rewrite IHslots;reflexivity]. Qed.
Theorem input_word input data m array index value:
 inputMemory input data(set64 m array index value)=set64(inputMemory input data m)array index value.
Proof. reflexivity. Qed.
Theorem input_global input data m key value:
 inputMemory input data(setGlobal m key value)=setGlobal(inputMemory input data m)key value.
Proof. reflexivity. Qed.
Theorem input_half input data m array index value:
 inputMemory input data(set32 m array index value)=set32(inputMemory input data m)array index value.
Proof. reflexivity. Qed.
Theorem input_bulk_words input data m dst di src si count:
 inputMemory input data(copy64 m dst di src si count)=copy64(inputMemory input data m)dst di src si count.
Proof. revert m di si;induction count;intros m di si;cbn[copy64];[reflexivity|rewrite IHcount;reflexivity]. Qed.
Theorem input_bulk_bytes input data m dst di bs si count:
 inputMemory input data(copy8w m dst di bs si count)=copy8w(inputMemory input data m)dst di bs si count.
Proof. revert m di si;induction count;intros m di si;cbn[copy8w];[reflexivity|rewrite IHcount;reflexivity]. Qed.
End AguaLInputView.
Print Assumptions AguaLInputView.input_bulk_bytes.
